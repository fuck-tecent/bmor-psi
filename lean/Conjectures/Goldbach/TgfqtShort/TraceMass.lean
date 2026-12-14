import Conjectures.Goldbach.TgfqtShort.Characters
import Conjectures.Goldbach.TgfqtShort.SymmetricPowers

/-
A uniform bound for the coefficients of the two-class expansion.

For each polynomial we recover the weight from its distinct roots. Splitting
series and finite approximations give the p-adic bound required in the Hankel
argument. We sum the costs over all layers, then use the degree window to
absorb the resulting coefficient sum into the specified power of q.
-/

noncomputable section
namespace TgfqtShortProof

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate

variable {K L : Type} [Field K] [Field L] {m n k D : ℕ}
variable [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

def archBase (q : ℝ) := q^((1:ℝ)/24)

theorem archBase_pow {q : ℝ} (hq : 0 < q) : (archBase q)^12 = Real.sqrt q := by
  rw [archBase,← Real.rpow_mul_natCast hq.le,Real.sqrt_eq_rpow]
  congr 1
  norm_num

theorem archBase_lb {q : ℝ} (hq : (2:ℝ)^24 < q) : 2 < archBase q := by
  unfold archBase
  have he : ((2:ℝ)^24)^((1:ℝ)/24) = 2 := by
    rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  exact he.symm.trans_lt (Real.rpow_lt_rpow (by norm_num) hq (by norm_num))

theorem doubled_le {k n : ℕ} (hk : k ≤ n) : 2*(k:ℝ) ≤ 2^n := by
  suffices 2*n ≤ 2^n by
    exact_mod_cast (show 2*k ≤ 2^n by omega)
  clear hk
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    by_cases h : n = 0
    · simp [h]
    omega

theorem arch_ap_bound {q : ℝ} (hq : 2 < archBase q) (hq0 : 0 < q) {n s m : ℕ}
    (hmn : m ≤ n) (hs : 1 ≤ s) :
    2 * ((m:ℝ) * Real.sqrt (q^s)^n) ≤ ((archBase q^n)^13)^s := by
  let b := archBase q
  have hb : 1 < b := by unfold b; linarith
  have hb0 : 0 < b := zero_lt_one.trans hb
  have he : Real.sqrt (q^s) = (Real.sqrt q)^s := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq0.le,
      ← Real.rpow_natCast_mul hq0.le,mul_comm (s:ℝ)]
  rw [he,← archBase_pow hq0,← mul_assoc]
  have hx : 2*(m:ℝ) ≤ b^(n*s) :=
    (doubled_le hmn).trans ((pow_le_pow_left₀ (by norm_num) hq.le n).trans
      (pow_le_pow_right₀ hb.le (Nat.le_mul_of_pos_right _ hs)))
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ((b^12)^s)^n)).trans_eq ?_
  simp only [b, ← pow_mul,← pow_add]
  congr 1
  ring

theorem arch_aps {g a b : K[X]} (hg : g.Monic) (hsq : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n)
    (hq : (2:ℝ)^24 < Fintype.card K) {s : ℕ} (hs : 1 ≤ s) :
    |liftedAP p n g a s - liftedAP p n g b s| ≤ ((archBase (Fintype.card K)^n)^13)^s := by
  let _ : NeZero s := ⟨by omega⟩
  let E := FiniteField.Extension K p s
  let _ := Fintype.ofFinite E
  let i := algebraMap K E
  have he : (Fintype.card E : ℝ) = (Fintype.card K : ℝ)^s := by
    rw [Module.card_eq_pow_finrank (K:=K),FiniteField.finrank_extension K p s,Nat.cast_pow]
  have hsf : Squarefree (g.map i) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hsq).map
  have ht := weil_pair (hg.map i) hsf (ha.map (mapRingHom i))
    (hb.map (mapRingHom i)) (hm.trans hn)
  rw [natDegree_map,he] at ht
  rw [liftedAP_pos,liftedAP_pos]
  exact ht.trans (arch_ap_bound (archBase_lb hq) (by positivity) (by omega) hs)

def aptRadius (q : ℝ) (n : ℕ) := (archBase q^n)^14

def rowInput (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (g a : K[X]) (L : ℕ) :=
  let R := aptRadius (Fintype.card K) n
  capped (fun s => (apZ p n g a s : ℂ_[p])) R (R^L)

theorem aptRadius_eq {q : ℝ} (hq : 0 ≤ q) : aptRadius q n = q^((7:ℝ)*n/12) := by
  rw [aptRadius,archBase,← pow_mul,← Real.rpow_mul_natCast hq]
  push_cast
  congr 1
  ring

theorem ap_mass {g a b : K[X]} (hg : g.Monic) (hsq : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n)
    (hn2 : 2 ≤ n) (hq : (2:ℝ)^24 < Fintype.card K)
    {L₁ L₂ : ℕ} (h₁ : rowInput p n g a L₁) (h₂ : rowInput p n g b L₂) :
    expansion (fun s => liftedAP p n g a s - liftedAP p n g b s)
      (2 * ((56:ℝ)*(L₁+L₂:ℕ)+1)) := by
  obtain ⟨ha₁,ha₂⟩ := integer_ap p hg hm hn a
  obtain ⟨hb₁,hb₂⟩ := integer_ap p hg hm hn b
  have hs : 4 < archBase (Fintype.card K)^n := by
    calc
      (4:ℝ) = 2^2 := by norm_num
      _ < archBase (Fintype.card K)^2 :=
        pow_lt_pow_left₀ (archBase_lb hq) (by norm_num) (by norm_num)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [archBase_lb hq]) hn2
  have hbound (s : ℕ) (h : 1 ≤ s) : |((apZ p n g a s - apZ p n g b s:ℤ):ℝ)| ≤
      ((archBase (Fintype.card K)^n)^13)^s := by
    rw [Int.cast_sub,ha₂ _ h,hb₂ _ h]
    exact arch_aps p hg hsq ha hb hm hn hq h
  have hr : 0 < aptRadius (Fintype.card K) n := by unfold aptRadius; positivity
  unfold rowInput at h₁ h₂
  have hc := capped.add hr h₁ (capped.neg h₂)
  rw [← pow_add] at hc
  have hh := quantitative_expansion (p:=p) (ha₁.sub hb₁) hs (L:=L₁+L₂) hbound (by
    simpa only [aptRadius,Int.cast_add,Int.cast_neg,sub_eq_add_neg] using hc)
  exact hh.congr fun s h => by rw [Int.cast_sub,ha₂ _ h,hb₂ _ h]

end

section
open Dwork Finset Filter
open scoped Classical Topology BigOperators

/- Express the local weight in terms of distinct prime divisors. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f P Q : K[X]}

def distinct (f : K[X]) := (denominators f).filter Irreducible

omit [Fintype K] [DecidableEq K] in
theorem irred_degree_pos (hm : P.Monic) (hi : Irreducible P) : 1 ≤ P.natDegree :=
  hm.natDegree_pos.mpr (fun he => hi.not_isUnit (he.symm ▸ isUnit_one))

theorem mem_distinct (hf : f.Monic) :
    P ∈ distinct f ↔ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  rw [distinct,mem_filter,denom_iff hf]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h =>
    ⟨⟨h.1,irred_degree_pos h.1 h.2.1,h.2.2⟩,h.2.1⟩⟩

theorem distinct_ne (hf : f.Monic) (hn : 1 ≤ f.natDegree) : (distinct f).Nonempty := by
  obtain ⟨P,hP⟩ := exists_monic_irreducible_factor f
    (fun h => by rw [natDegree_eq_zero_of_isUnit h] at hn; omega)
  exact ⟨P,(mem_distinct hf).mpr hP⟩

theorem distinct_deg (hf : f.Monic) :
    (∑ P ∈ distinct f, P.natDegree) ≤ f.natDegree := by
  have hw (P : K[X]) (h : P ∈ distinct f) : (P.natDegree:ℝ) = Λ P := by
    obtain ⟨hm,hi,_⟩ := (mem_distinct hf).mp h
    simpa only [pow_one] using (lambda_pow hm hi le_rfl).symm
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_sum,sum_congr rfl hw,← sum_divisors hf]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ h _ => (weight_range ((denom_iff hf).mp h).1).1

omit [Fintype K] [DecidableEq K] in
theorem power_since_only (hf : f.Monic) (h : ∀ Q : K[X], Q.Monic → Irreducible Q → Q ∣ f → Q = P) :
    ∃ k : ℕ, f = P^k := by
  induction f using (measure (natDegree (R:=K))).wf.induction with
  | _ f ih =>
    by_cases h0 : f.natDegree = 0
    · exact ⟨0,by rw [pow_zero]; exact hf.natDegree_eq_zero.mp h0⟩
    obtain ⟨Q,hQ,hi,hq⟩ := exists_monic_irreducible_factor f
      (fun hu => h0 (natDegree_eq_zero_of_isUnit hu))
    have he := h Q hQ hi hq
    subst Q
    obtain ⟨g,rfl⟩ := hq
    have hg := hQ.of_mul_monic_left hf
    have hl : g.natDegree < (P*g).natDegree := by
      rw [natDegree_mul hQ.ne_zero hg.ne_zero]
      exact Nat.lt_add_of_pos_left (irred_degree_pos hQ hi)
    obtain ⟨k,hk⟩ := ih g hl hg (fun R hr hr' hd => h _ hr hr' (hd.trans (dvd_mul_left _ _)))
    exact ⟨k+1,by rw [pow_succ',hk]⟩

theorem distinct_value (hf : f.Monic) (hp : P ∈ distinct f) :
    Λ f = if (distinct f).erase P = ∅ then (P.natDegree:ℝ) else 0 := by
  obtain ⟨hm,hi,hp'⟩ := (mem_distinct hf).mp hp
  split
  · rename_i he
    have hh : ∀ Q : K[X], Q.Monic → Irreducible Q → Q ∣ f → Q = P := by
      intro Q hQ hI hD
      by_contra hn
      have hq := mem_erase.mpr ⟨hn,(mem_distinct hf).mpr ⟨hQ,hI,hD⟩⟩
      rw [he] at hq
      exact notMem_empty Q hq
    obtain ⟨k,rfl⟩ := power_since_only hf hh
    apply lambda_pow hm hi
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,pow_zero] at hp'
    exact hi.not_isUnit (isUnit_of_dvd_one hp')
  rename_i he
  apply lambda_eq_zero_of_not_prime_pow
  rintro ⟨Q,hQ,hI,k,_,hfk⟩
  apply he
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  obtain ⟨hne,hS⟩ := mem_erase.mp hS
  obtain ⟨hs,hIs,hd⟩ := (mem_distinct hf).mp hS
  rw [hfk] at hp' hd
  have h1 := eq_of_monic_of_associated hm hQ (hi.associated_of_dvd hI (hi.prime.dvd_of_dvd_pow hp'))
  have h2 := eq_of_monic_of_associated hs hQ (hIs.associated_of_dvd hI (hIs.prime.dvd_of_dvd_pow hd))
  exact hne (h2.trans h1.symm)

theorem lambda_integer (f : K[X]) : ((⌊Λ f⌋ : ℤ):ℝ) = Λ f := by
  by_cases h : Λ f = 0
  · simp [h]
  obtain ⟨P,hm,hi,k,hk,rfl⟩ := not_not.mp (mt lambda_eq_zero_of_not_prime_pow h)
  rw [lambda_pow hm hi hk,Int.floor_natCast,Int.cast_natCast]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f P Q : K[X]}

open scoped IntermediateField

variable {L : Type} [Field L] [Fintype L] [Algebra K L] [Module.Finite K L]

def minFiber (K L : Type) [Field K] [DecidableEq K] [Field L] [Algebra K L] [Fintype L]
    (P : K[X]) := (univ : Finset L).filter fun x => minpoly K x = P

theorem min_degree (K : Type) [Field K] [Algebra K L] [Module.Finite K L] (x : L) :
    Module.finrank K L = (minpoly K x).natDegree * Module.finrank K⟮x⟯ L := by
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K x),Module.finrank_mul_finrank]

theorem min_card (L : Type) [Field L] [Fintype L] [Algebra K L] [Module.Finite K L]
    (hm : P.Monic) (hi : Irreducible P) :
    (minFiber K L P).card =
      if P.natDegree ∣ Module.finrank K L then P.natDegree else 0 := by
  split
  · rename_i hd
    obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by
      rw [h,mul_zero] at hk
      exact Module.finrank_pos.ne' hk
    have he : minFiber K L P = orbitFiber K L (P^k) := by
      ext x
      simp only [minFiber,orbitFiber,mem_filter,mem_univ,true_and]
      constructor
      · intro hx
        rw [orbitPoly,hx]
        have hu := min_degree K x
        rw [hx,hk] at hu
        rw [Nat.eq_of_mul_eq_mul_left (irred_degree_pos hm hi) hu]
      intro hx
      have h0 := orbit_zero K x
      rw [hx,map_pow] at h0
      exact (minpoly.eq_of_irreducible_of_monic hi (eq_zero_of_pow_eq_zero h0) hm).symm
    rw [he]
    apply (Nat.cast_inj (R:=ℝ)).mp
    rw [orbitFiber_eq K L _ (mem_mon_iff.mpr ⟨hm.pow _,by rw [natDegree_pow,hk,mul_comm]⟩)]
    exact lambda_pow hm hi hk0
  rename_i hd
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  have he := min_degree K x
  rw [(mem_filter.mp hx).2] at he
  exact hd ⟨_,he⟩

def factorCount (f : K[X]) (s : ℕ) := ∑ P ∈ distinct f, if P.natDegree ∣ s then P.natDegree else 0

theorem factorCount_eq (L : Type) [Field L] [Fintype L] [DecidableEq L] [Algebra K L] [Module.Finite K L]
    (hf : f.Monic) :
    factorCount f (Module.finrank K L) =
      ((univ : Finset L).filter fun x => aeval x f = 0).card := by
  let S := (univ : Finset L).filter fun x => aeval x f = 0
  have h (x : L) (hx : x ∈ S) : minpoly K x ∈ distinct f := by
    have hi := IsIntegral.of_finite K x
    exact (mem_distinct hf).mpr ⟨minpoly.monic hi,minpoly.irreducible hi,
      minpoly.dvd K x (mem_filter.mp hx).2⟩
  rw [Finset.card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun P hp => ?_
  obtain ⟨hm,hi,hpd⟩ := (mem_distinct hf).mp hp
  rw [← min_card L hm hi]
  congr 1
  ext x
  simp only [S,minFiber,mem_filter,mem_univ,true_and]
  refine ⟨fun hx => ⟨?_,hx⟩,And.right⟩
  obtain ⟨g,hg⟩ := hpd
  rw [hg,map_mul,← hx,minpoly.aeval,zero_mul]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f P Q : K[X]}

theorem IsZeta.alter [CommRing R] {T U : ℕ → R} {G : PS R} (h : IsZeta T G)
    (e : ∀ i, 1 ≤ i → U i = T i) : IsZeta U G := by
  have hh : logs U = logs T := by
    ext i
    rw [logs_coeff,logs_coeff]
    split
    · rfl
    rw [e i (by omega)]
  exact ⟨h.1,by rw [hh,h.2]⟩

theorem orbit_zeta_inv {d : ℕ} (hd : 1 ≤ d) :
    IsZeta (fun i => if d ∣ i then (d:ℤ) else 0) (invOneSubXPow d) := by
  refine ⟨constantCoeff_invOneSubXPow _,?_⟩
  rw [X_mul_derivative_invOneSubXPow hd]
  congr 1
  ext i
  rw [PowerSeries.coeff_mk,logs_coeff]
  by_cases hi : i = 0 <;> simp [hi]

theorem orbit_zeta {d : ℕ} (hd : 1 ≤ d) :
    IsZeta (fun i => - (if d ∣ i then (d:ℤ) else 0))
      (((1-X^d : ℤ[X])) : PS ℤ) := by
  obtain ⟨G,hG,he⟩ := (orbit_zeta_inv hd).reverse
  have hg : G = oneSubXPow d := by
    rw [← one_mul G,← oneSubXPow_mul_invOneSubXPow hd,mul_assoc,he,mul_one]
  rw [hg] at hG
  rw [Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_one]
  exact hG

omit [Fintype K] [DecidableEq K] in
theorem orbit_prod (S : Finset K[X]) (h : ∀ P ∈ S, 1 ≤ P.natDegree) :
    IsZeta (fun i => -((∑ P ∈ S, if P.natDegree ∣ i then P.natDegree else 0 : ℕ):ℤ))
      ((∏ P ∈ S, (1-X^P.natDegree) : ℤ[X]) : PS ℤ) := by
  induction S using Finset.induction_on with
  | empty => simpa using (null_isZeta (R:=ℤ))
  | @insert P S hp ih =>
    rw [Finset.prod_insert hp,Polynomial.coe_mul]
    refine ((orbit_zeta (h P (mem_insert_self _ _))).mul
      (ih fun _ hh => h _ (mem_insert_of_mem hh))).alter ?_
    intro i _
    simp [Finset.sum_insert hp,add_comm]

def lambdaPoly (f P : K[X]) : ℤ[X] :=
  (∑ i ∈ range P.natDegree, X^i) *
    ∏ Q ∈ (distinct f).erase P, (1-X^Q.natDegree)

theorem lambdaPoly_zeta (hf : f.Monic) (hp : P ∈ distinct f) :
    IsZeta (fun i => 1 - (factorCount f i : ℤ)) (lambdaPoly f P : PS ℤ) := by
  have h (Q : K[X]) (hQ : Q ∈ distinct f) : 1 ≤ Q.natDegree :=
    irred_degree_pos ((mem_distinct hf).mp hQ).1 ((mem_distinct hf).mp hQ).2.1
  have he : (lambdaPoly f P : PS ℤ) =
      invOneSubXPow 1 * ((∏ Q ∈ distinct f, (1-X^Q.natDegree) : ℤ[X]) : PS ℤ) := by
    have hx : (∏ Q ∈ distinct f, (1-X^Q.natDegree : ℤ[X])) =
        (1-X) * lambdaPoly f P := by
      rw [← Finset.mul_prod_erase _ _ hp,lambdaPoly,← mul_assoc,mul_comm (1-X),
        geom_sum_mul_neg]
    rw [hx,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_one,← mul_assoc]
    have hy : 1 - PowerSeries.X = oneSubXPow 1 := by simp [oneSubXPow]
    rw [hy,mul_comm _ (oneSubXPow 1),oneSubXPow_mul_invOneSubXPow le_rfl,one_mul]
  rw [he]
  refine ((orbit_zeta_inv le_rfl).mul (orbit_prod _ h)).alter (fun i _ => ?_)
  simp [factorCount,sub_eq_add_neg]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f P Q : K[X]}

theorem lambdaPoly_degree (hf : f.Monic) (hp : P ∈ distinct f) :
    (lambdaPoly f P).natDegree < f.natDegree := by
  have hl := distinct_deg hf
  rw [← Finset.add_sum_erase _ _ hp] at hl
  obtain ⟨hm,hi,_⟩ := (mem_distinct hf).mp hp
  have ht := irred_degree_pos hm hi
  have h1 : (∑ i ∈ range P.natDegree, (X:ℤ[X])^i).natDegree ≤ P.natDegree - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i h
    rw [natDegree_X_pow]
    have := mem_range.mp h
    omega
  have h2 : (∏ Q ∈ (distinct f).erase P, (1-X^Q.natDegree : ℤ[X])).natDegree ≤
      ∑ Q ∈ (distinct f).erase P, Q.natDegree := by
    refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun Q _ => ?_)
    exact (natDegree_sub_le _ _).trans (by simp)
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add h1 h2).trans_lt (by omega))

theorem lambdaPoly_value (hf : f.Monic) (hp : P ∈ distinct f) :
    (lambdaPoly f P).eval 1 = ⌊Λ f⌋ := by
  rw [distinct_value hf hp,lambdaPoly,eval_mul,eval_prod,eval_finsetSum]
  by_cases h : (distinct f).erase P = ∅
  · simp [h]
  obtain ⟨Q,hQ⟩ := nonempty_iff_ne_empty.mpr h
  rw [Finset.prod_eq_zero hQ (by simp),mul_zero,ite_eq_right h,Int.floor_zero]

def localSeries (p : ℕ) [Fact p.Prime] (f P : K[X]) :=
  PowerSeries.map (Int.castRingHom ℂ_[p]) (lambdaPoly f P : PS ℤ)

theorem localSeries_zeta (p : ℕ) [Fact p.Prime] (hf : f.Monic) (hp : P ∈ distinct f) :
    IsZeta (fun i => 1 - (factorCount f i : ℂ_[p])) (localSeries p f P) := by
  simpa [localSeries] using (lambdaPoly_zeta hf hp).map (Int.castRingHom ℂ_[p])

theorem localSeries_sum (p : ℕ) [Fact p.Prime] (hf : f.Monic) (hp : P ∈ distinct f) :
    (∑ i ∈ range f.natDegree, PowerSeries.coeff i (localSeries p f P)) = (⌊Λ f⌋ : ℤ) := by
  rw [← lambdaPoly_value hf hp,Polynomial.eval_eq_sum_range' (lambdaPoly_degree hf hp) 1]
  simp [localSeries,Polynomial.coeff_coe]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {d s j : ℕ}

theorem rel_subfield (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hs : 1 ≤ s) (hj : 1 ≤ j) :
    FqSubfield p d s ≤ FqSubfield p d (s*j) := by
  intro x hx
  have he := (mem_fqSubfield_of_pos hd hs).mp hx
  apply (mem_fqSubfield_of_pos hd (Nat.mul_pos hs hj)).mpr
  rw [← Nat.mul_assoc,pow_mul]
  clear hj
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,pow_mul,ih,he]

def relIncl (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hs : 1 ≤ s) (hj : 1 ≤ j) :
    FExt p d s →+* FExt p d (s*j) := Subfield.inclusion (rel_subfield p hd hs hj)

theorem rel_root_eq (hd : 1 ≤ d) (hs : 1 ≤ s) (hj : 1 ≤ j) {f : (FExt p d s)[X]}
    (hf : f.Monic) :
    factorCount f j = ((univ : Finset (FExt p d (s*j))).filter
      fun x => (f.map (relIncl p hd hs hj)).eval x = 0).card := by
  let _ := (relIncl p hd hs hj).toAlgebra
  have hr : Module.finrank (FExt p d s) (FExt p d (s*j)) = j := by
    apply Nat.pow_right_injective (show 2 ≤ Fintype.card (FExt p d s) from Fintype.one_lt_card)
    dsimp only
    rw [← Module.card_eq_pow_finrank,card_fqSubfield p d s hd hs,
      card_fqSubfield p d (s*j) hd (Nat.mul_pos hs hj),← Nat.mul_assoc,pow_mul]
  have he := factorCount_eq (FExt p d (s*j)) hf
  rw [hr] at he
  simp only [Polynomial.eval_map]
  exact he

def xyEquiv (K : Type) : K × K ≃ (Bool → K) where
  toFun x b := if b then x.2 else x.1
  invFun z := (z false,z true)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

theorem rel_sum (hd : 1 ≤ d) (hs : 1 ≤ s) (hj : 1 ≤ j) {f : (FExt p d s)[X]}
    (hf : f.Monic) :
    (∑ z : Bool → FExt p d (s*j), psiField p d (s*j)
      (z true * (f.map (relIncl p hd hs hj)).eval (z false))) =
      (p:ℂ_[p])^(d*(s*j)) * (factorCount f j:ℂ_[p]) := by
  rw [← Equiv.sum_comp (xyEquiv _),Fintype.sum_prod_type]
  simp only [xyEquiv,Equiv.coe_fn_mk,ite_true,Bool.false_eq_true,ite_false,char_ortho]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← rel_root_eq hd hs hj hf,
    card_fqSubfield p d (s*j) hd (Nat.mul_pos hs hj),Nat.cast_pow,mul_comm]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

def cutTheta (p : ℕ) [Fact p.Prime] (N : ℕ) (x : ℂ_[p]) :=
  ∑ i ∈ range N, (artinHasseCoeff p i : ℂ_[p]) * (dworkGamma p * x)^i

theorem cutTheta_limit {x : ℂ_[p]} (h : ‖x‖ ≤ 1) :
    Tendsto (fun N => cutTheta p N x) atTop (𝓝 (dworkTheta p x)) := by
  have hs : Summable (fun i : ℕ => (artinHasseCoeff p i : ℂ_[p]) * (dworkGamma p * x)^i) := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg _) (norm_dworkGamma_lt_one (p:=p)))
    intro i
    rw [norm_mul,norm_pow,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (norm_artinHasseCoeff_le_one i)).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) h) i)
  rw [dworkTheta_def]
  exact hs.hasSum.tendsto_sum_nat

def parEval [One R] (u : Option J) (x : J → R) := match u with
  | none => 1
  | some i => x i

def localRate (p : ℕ) := 5 / (6*((p:ℝ)-1))

variable [Fintype J]

theorem Envelope.pow {c : ℝ} {F : (J → ℂ_[p]) → ℂ_[p]} (h : Envelope F c) (k : ℕ) :
    Envelope (fun z => F z ^ k) (c*k) := by
  induction k with
  | zero => simpa using (one (p:=p) (J:=J))
  | succ k ih =>
    simp only [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

theorem gamma_param {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (u : Option J) :
    Envelope (fun x => (dworkGamma p * c) * parEval u x) (localRate p) := by
  have hp := sub_pos.mpr (prime_real_lower p)
  have he : orderBound (dworkGamma p*c) (1/((p:ℝ)-1)) := by
    rw [orderBound,norm_mul,← neg_div,norm_dworkGamma]
    exact mul_le_of_le_one_right (by positivity) hc
  cases u with
  | none =>
    simp only [parEval,mul_one]
    apply Envelope.const (he.mono _)
    unfold localRate
    field_simp
    norm_num
  | some j =>
    let v : Lattice J := fun i => if j = i then 1 else 0
    have hv : localRate p + cost p v = 1/((p:ℝ)-1) := by
      have h : height v = 1 := by simp [v,height]
      rw [localRate,cost,h,Nat.cast_one,← div_div,← div_div]
      ring
    have h : orderBound (dworkGamma p*c) (localRate p + cost p v) := by rw [hv]; exact he
    refine (Envelope.single h).congr (fun x => ?_)
    simp [v,parEval,monValue,mul_comm]

end

/- Approximate each splitting series by finite polynomials. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

abbrev LocalBatch (p : ℕ) [Fact p.Prime] (J : Type) :=
  Batch Bool ((J → ℂ_[p]) → ℂ_[p])

def freeze (B : LocalBatch p J) (z : J → ℂ_[p]) := B.map (fun f => f z)

variable [Fintype J] {n : ℕ}

def localControl (P : (J → ℂ_[p]) → (Bool → ℂ_[p]) → ℂ_[p]) (n : ℕ) :=
  ∃ B : LocalBatch p J, (∀ z x, P z x = (freeze B z).value x) ∧
    ∀ i ∈ B.s, B.v i false ≤ n*B.v i true ∧
      Envelope (B.a i) (localRate p * B.v i true)

namespace localControl

variable {P Q : (J → ℂ_[p]) → (Bool → ℂ_[p]) → ℂ_[p]}

theorem one (n : ℕ) :
    localControl (fun (_ : J → ℂ_[p]) (_ : Bool → ℂ_[p]) => (1:ℂ_[p])) n := by
  refine ⟨Batch.atom 0 1,fun z x => ?_,fun i _ => ?_⟩
  · simp [freeze,Batch.map,Batch.value,Batch.atom,monValue]
  exact ⟨by simp [Batch.atom],by
    simp only [Batch.atom,Pi.zero_apply,Nat.cast_zero,mul_zero]
    exact Envelope.one⟩

theorem mul (h : localControl P n) (h' : localControl Q n) :
    localControl (fun z x => P z x * Q z x) n := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  refine ⟨A.joint B 1,fun z x => ?_,?_⟩
  · change _ = ((freeze A z).joint (freeze B z) 1).value x
    simp [Batch.value_joint,hA,hB]
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hi,hx⟩ := ha i hi
  obtain ⟨hj,hy⟩ := hb j hj
  simp only [Batch.joint,one_smul,Pi.add_apply,Nat.cast_add,mul_add]
  exact ⟨Nat.add_le_add hi hj,hx.mul hy⟩

theorem prod {I : Type} (s : Finset I)
    (F : I → (J → ℂ_[p]) → (Bool → ℂ_[p]) → ℂ_[p])
    (h : ∀ i ∈ s, localControl (F i) n) :
    localControl (fun z x => ∏ i ∈ s, F i z x) n := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (p:=p) (J:=J) n)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

def xyDegree (a : ℕ) : Lattice Bool := fun t => if t then 1 else a

def atomCoeff (c : ℂ_[p]) (u : Option J) (k : ℕ) (z : J → ℂ_[p]) :=
  (artinHasseCoeff p k : ℂ_[p]) * ((dworkGamma p * c) * parEval u z)^k

theorem monoThetaEstimate {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (u : Option J)
    (a k : ℕ) :
    Envelope (atomCoeff c u k) (localRate p * (k • xyDegree a) true) := by
  have he : (k • xyDegree a) true = k := by simp [xyDegree]
  rw [he]
  have hh := ((gamma_param hc u).pow k).scale (orderBound.at_zero (norm_artinHasseCoeff_le_one (p:=p) k))
  rw [zero_add] at hh
  exact hh

omit [Fintype J] in
theorem atomCoeff_term (c : ℂ_[p]) (u : Option J) (a k : ℕ) (z : J → ℂ_[p]) (x : Bool → ℂ_[p]) :
    (artinHasseCoeff p k : ℂ_[p]) * (dworkGamma p * (c * parEval u z * x true * x false ^ a))^k =
      monValue (k • xyDegree a) x * atomCoeff c u k z := by
  rw [monValue_smul]
  simp only [atomCoeff,monValue,Fintype.prod_bool,xyDegree,ite_true,Bool.false_eq_true,
    ite_false,pow_one,mul_pow]
  ring

theorem monoTheta {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (u : Option J) {a : ℕ} (ha : a ≤ n)
    (N : ℕ) :
    localControl (fun z x => cutTheta p N (c * parEval u z * x true * x false ^ a)) n := by
  let B : LocalBatch p J := ⟨ℕ,range N,atomCoeff c u,fun k => k • xyDegree a⟩
  refine ⟨B,fun z x => ?_,?_⟩
  · unfold cutTheta
    apply Finset.sum_congr rfl
    intro k _
    exact atomCoeff_term c u a k z x
  intro k _
  refine ⟨?_,monoThetaEstimate hc u a k⟩
  change (k • xyDegree a) false ≤ n * (k • xyDegree a) true
  simp only [Pi.smul_apply,smul_eq_mul,xyDegree,Bool.false_eq_true,ite_false,ite_true,mul_one]
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ ha

end localControl

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

structure Family (p d : ℕ) [Fact p.Prime] (J : Type) (n : ℕ) where
  α : Type
  u : Finset α
  c : α → FExt p d 1
  a : α → ℕ
  par : α → Option J
  bound : ∀ i ∈ u, a i ≤ n

namespace Family

variable (P : Family p d J n)

def eval (t : J → FExt p d s) (x : FExt p d s) :=
  ∑ i ∈ P.u, fqSubfieldIncl p d s (P.c i) * parEval (P.par i) t * x^(P.a i)

def step (N : ℕ) (b : ZMod d) (z : J → ℂ_[p]) (x : Bool → ℂ_[p]) :=
  ∏ i ∈ P.u, cutTheta p N ((allLift (P.c i))^(p^b.val) *
    parEval (P.par i) z * x true * x false^(P.a i))

theorem step_good (N : ℕ) (b : ZMod d) : localControl (P.step N b) n := by
  unfold step
  refine localControl.prod P.u (fun i z x => cutTheta p N ((allLift (P.c i))^(p^b.val) *
    parEval (P.par i) z * x true * x false^(P.a i))) ?_
  intro i hi
  apply localControl.monoTheta _ _ (P.bound i hi)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)

omit [Fintype J] in
theorem phase_constant (hd : 1 ≤ d) (c : FExt p d 1) (k : ℕ) :
    allLift c ^ p^(k : ZMod d).val = allLift c ^ p^k := by
  have _ : NeZero d := ⟨by omega⟩
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div k d,Nat.add_comm,pow_add,pow_mul p d,pow_mul]
  rw [allLift,teich_base_frob c hd (k/d)]

omit [Fintype J] in
theorem par_power (u : Option J) (t : J → FExt p d s) (k : ℕ) :
    parEval u (fun j => allLift (t j)^(p^k)) = allLift (parEval u t)^(p^k) := by
  cases u <;> simp [parEval,allLift,teichLift_one]

omit [Fintype J] in
theorem lift_mul (x y : FExt p d s) :
    allLift (x*y) = allLift x * allLift y := teichLift_mul _ _

omit [Fintype J] in
theorem lift_pow (x : FExt p d s) (k : ℕ) :
    allLift (x^k) = allLift x ^ k := teichLift_pow _ _

def atTime (N k : ℕ) (t : J → FExt p d s) (x : Bool → FExt p d s) :=
  P.step N k (fun j => allLift (t j)^(p^k)) (fun i => allLift (x i)^(p^k))

def term (i : P.α) (t : J → FExt p d s) (x : Bool → FExt p d s) :=
  fqSubfieldIncl p d s (P.c i) * parEval (P.par i) t * x true * x false^(P.a i)

end Family

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

theorem forward_prod [CommMonoid R] (f : ℕ → R) (k : ℕ) :
    forward f k = ∏ i ∈ range k, f i := by
  induction k with
  | zero => simp [forward]
  | succ k ih => rw [forward,prod_range_succ,ih,mul_comm]

namespace Family

variable (P : Family p d J n)

omit [Fintype J] in
theorem atTime_eq (hd : 1 ≤ d) (N k : ℕ) (t : J → FExt p d s) (x : Bool → FExt p d s) :
    P.atTime N k t x = ∏ i ∈ P.u, cutTheta p N (allLift (P.term i t x)^(p^k)) := by
  unfold atTime step
  refine prod_congr rfl fun i _ => ?_
  simp only [phase_constant hd,par_power,term,lift_mul,lift_pow,mul_pow]
  have hc : allLift (fqSubfieldIncl p d s (P.c i)) = allLift (P.c i) := rfl
  rw [hc,← pow_mul,← pow_mul (allLift (x false)),Nat.mul_comm (p^k)]

omit [Fintype J] in
theorem atTime_limit (hd : 1 ≤ d) (hs : 1 ≤ s)
    (t : J → FExt p d s) (x : Bool → FExt p d s) :
    Tendsto (fun N => forward (fun k => P.atTime N k t x) (d*s)) atTop
      (𝓝 (psiField p d s (x true * P.eval t (x false)))) := by
  have he : x true * P.eval t (x false) = ∑ i ∈ P.u, P.term i t x := by
    rw [eval,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by unfold term; ring
  rw [he,sum_to_prod]
  have hq (N : ℕ) : forward (fun k => P.atTime N k t x) (d*s) =
      ∏ i ∈ P.u, ∏ k ∈ range (d*s), cutTheta p N (allLift (P.term i t x)^(p^k)) := by
    simp only [forward_prod,atTime_eq _ hd]
    rw [Finset.prod_comm]
  simp only [hq]
  refine tendsto_finsetProd _ fun i _ => ?_
  rw [psiField,← prod_dworkTheta_teichLift_eq_canonicalAddChar hd hs]
  refine tendsto_finsetProd _ fun k _ => cutTheta_limit ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)

end Family

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

open Polynomial

namespace Family

variable (P : Family p d J n)

def realizes (hd : 1 ≤ d) (hs : 1 ≤ s) (t : J → FExt p d s) (f : (FExt p d s)[X]) :=
  ∀ j (hj : 1 ≤ j) (x : FExt p d (s*j)),
    P.eval (relIncl p hd hs hj ∘ t) x = (f.map (relIncl p hd hs hj)).eval x

def approx (N : ℕ) (t : J → FExt p d s) (j : ℕ) :=
  ((p:ℂ_[p])^(d*(s*j)))⁻¹ * ∑ x : Bool → FExt p d (s*j),
    forward (fun k => P.step N k (fun i => allLift (t i)^(p^k))
      (fun i => allLift (x i)^(p^k))) (d*(s*j))

omit [Fintype J] in
theorem approx_limit {t : J → FExt p d s} {f : (FExt p d s)[X]}
    {hd : 1 ≤ d} {hs : 1 ≤ s} (h : P.realizes hd hs t f) (hf : f.Monic) (hj : 1 ≤ j) :
    Tendsto (fun N => P.approx N t j) atTop (𝓝 (factorCount f j:ℂ_[p])) := by
  have hp : (p:ℂ_[p])^(d*(s*j)) ≠ 0 := pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)
  conv_rhs => rw [← inv_mul_cancel_left₀ hp (factorCount f j:ℂ_[p]),← rel_sum hd hs hj hf]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun x _ => ?_)
  rw [← h j hj]
  exact P.atTime_limit hd (Nat.mul_pos hs hj) (relIncl p hd hs hj ∘ t) x

omit [Fintype J] in
theorem coeff_limit {t : J → FExt p d s} {f : (FExt p d s)[X]}
    {hd : 1 ≤ d} {hs : 1 ≤ s} (h : P.realizes hd hs t f) (hf : f.Monic) (hn : 1 ≤ f.natDegree)
    {Z : ℕ → PS ℂ_[p]}
    (hz : ∀ N, IsZeta (fun j => 1 - P.approx N t j) (Z N)) :
    Tendsto (fun N => ∑ i ∈ range f.natDegree, PowerSeries.coeff i (Z N)) atTop
      (𝓝 ((⌊FqtBezoutUnitsAndProgressionAvgAux.Λ f⌋:ℤ):ℂ_[p])) := by
  obtain ⟨Q,hQ⟩ := distinct_ne hf hn
  rw [← localSeries_sum p hf hQ]
  exact tendsto_finsetSum _ fun i _ => zeta_limit hz (localSeries_zeta p hf hQ)
    (fun _ hj => tendsto_const_nhds.sub (P.approx_limit h hf hj)) i

end Family

end

/- Combine the two signs of the local determinant. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

def wedge (n m : ℕ) : Gate Bool where
  ok v := v false ≤ n * v true
  first := by simp
  plus := by
    intro a b ha hb
    rw [Pi.add_apply,Pi.add_apply,mul_add]
    exact Nat.add_le_add ha hb
  scale := by
    intro a k hk
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm n k]
    exact Nat.mul_le_mul_left_iff hk
  bound := m

def axisHeight (v : Lattice Bool) := 5 * (v true:ℝ) / 6

def axisCost (A : Finset Bool) := 1 - (A.card:ℝ)

def axisFactor (p : ℕ) [Fact p.Prime] (A : Finset Bool) :=
  (p:ℂ_[p])^(Fintype.card Bool - A.card) * (p:ℂ_[p])⁻¹

theorem axis_order (p : ℕ) [Fact p.Prime] (A : Finset Bool) :
    orderBound (axisFactor p A) (axisCost A) := by
  apply ((orderBound.prime_pow _).mul orderBound.prime_inv).mono
  rw [Nat.cast_sub (card_le_univ _),axisCost,Fintype.card_bool]
  push_cast
  linarith

theorem axis_charge {i j v : Lattice Bool} (h : p • i = j + v) :
    localRate p * v true = ((p:ℝ)*axisHeight i - axisHeight j)/((p:ℝ)-1) := by
  have he := congrFun h true
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at he
  have hr : (p:ℝ)*i true = (j true:ℝ)+v true := by exact_mod_cast he
  have hp := sub_pos.mpr (prime_real_lower p)
  rw [localRate,axisHeight,axisHeight]
  field_simp
  linarith

theorem axis_low {n m : ℕ} {A : Finset Bool} (v : (wedge n m).window A) :
    -1/6 ≤ axisHeight v.val + axisCost A := by
  by_cases h : A.card ≤ 1
  · have ha : (A.card:ℝ) ≤ 1 := by exact_mod_cast h
    unfold axisHeight axisCost
    linarith [Nat.cast_nonneg (α:=ℝ) (v.val true)]
  have h2 : A.card = 2 := by
    have hc := card_le_univ A
    rw [Fintype.card_bool] at hc
    omega
  have hu : A = univ := eq_univ_of_card A (by rw [Fintype.card_bool,h2])
  have hp : (1:ℝ) ≤ v.val true := by
    exact_mod_cast (in_window.mp v.property).2.2 true (by rw [hu]; exact mem_univ _)
  unfold axisHeight axisCost
  rw [h2]
  push_cast
  linarith

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

structure LocalSystem (p d : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (n : ℕ) where
  m : ℕ
  B : ZMod d → LocalBatch p J
  fits : ∀ b, (B b).fits (wedge n m)
  level : ∀ b i, i ∈ (B b).s → Envelope ((B b).a i) (localRate p * (B b).v i true)

theorem Family.system [NeZero d] (P : Family p d J n) (N : ℕ) :
    ∃ S : LocalSystem p d J n, ∀ b z x, P.step N b z x = (freeze (S.B b) z).value x := by
  have hh := P.step_good N
  unfold localControl at hh
  choose B he h using hh
  obtain ⟨m,hm⟩ := finite_bound B
  exact ⟨⟨m,B,fun b i hi => ⟨(h b i hi).1,(hm b i hi).2⟩,fun b i hi => (h b i hi).2⟩,he⟩

namespace LocalSystem

variable (S : LocalSystem p d J n) (A : Finset Bool)

abbrev Index := ↥((wedge n S.m).window A)

def rawOp (b : ZMod d) (z : J → ℂ_[p]) : Matrix (S.Index A) (S.Index A) ℂ_[p] :=
  Batch.transfer (wedge n S.m) A p (freeze (S.B b) z)

theorem entry_level (b : ZMod d) (i j : S.Index A) :
    Envelope (fun z => S.rawOp A b z i j)
      (((p:ℝ)*axisHeight i.val - axisHeight j.val)/((p:ℝ)-1)) := by
  let B := S.B b
  refine Envelope.sum B.s (fun u z =>
    if p • i.val = j.val + B.v u then B.a u z else 0) ?_
  intro u hu
  by_cases h : p • i.val = j.val + B.v u
  · simp only [ite_eq_left h,← axis_charge h]
    exact S.level b u hu
  simp only [ite_eq_right h]
  exact Envelope.zero _

def region : Frame p d J (S.Index A) where
  op b z := axisFactor p A • S.rawOp A b z
  T i := axisHeight i.val
  e _ := axisCost A
  low := axis_low
  level b i j := (S.entry_level A b i j).scale (axis_order p A)

omit [Fintype J] in
theorem lift_period (hs : 1 ≤ s) (hd : 1 ≤ d) (t : J → FExt p d s) :
    ∀ i, (fun k : ℕ => fun j => allLift (t j)^(p^k)) (d*s+i) =
      (fun j => allLift (t j)^(p^i)) := by
  intro i
  ext j
  dsimp only
  rw [pow_add,pow_mul,allLift,teichLift_pow_eq_self (Nat.mul_pos hd hs)
    ((mem_fqSubfield_of_pos hd hs).mp (t j).property)]

end LocalSystem

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

theorem Frame.period_rep {I : Type} [Fintype I] [DecidableEq I]
    (F : Frame p d J I) (hs : 1 ≤ s) (hd : 1 ≤ d) (t : J → FExt p d s) (j : ℕ) :
    forward (fun k => F.op k (fun i => allLift (t i)^(p^k))) (d*(s*j)) = F.period s t ^ j := by
  rw [← Nat.mul_assoc]
  apply forward_rep
  intro k
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  exact congrArg (F.op k) (LocalSystem.lift_period hs hd t k)

theorem mask_scale (p : ℕ) [Fact p.Prime] (A : Finset Bool) (k : ℕ) (x : ℂ_[p]) :
    ((p:ℂ_[p])^k)⁻¹ * (maskCoeff A ((p^k:ℕ):ℂ_[p]) • x) =
      (-1:ℂ_[p])^A.card * (axisFactor p A ^ k * x) := by
  simp only [maskCoeff,axisFactor,Nat.cast_pow,smul_eq_mul,mul_pow,inv_pow,← pow_mul]
  rw [Nat.mul_comm k]
  ring

namespace LocalSystem

variable (S : LocalSystem p d J n)

def maskResult (A : Finset Bool) (t : J → FExt p d s) (j : ℕ) :=
  ((((S.region A).period s t)^j).trace)

theorem region_trace (hd : 1 ≤ d) (hs : 1 ≤ s) (A : Finset Bool)
    (t : J → FExt p d s) (j : ℕ) :
    S.maskResult A t j =
      axisFactor p A ^ (d*(s*j)) *
        (forward (fun k => S.rawOp A k (fun i => allLift (t i)^(p^k))) (d*(s*j))).trace := by
  rw [maskResult,← Frame.period_rep _ hs hd]
  simp only [region,forward_smul,Matrix.trace_smul,smul_eq_mul]

theorem mask_formula (hd : 1 ≤ d) (hs : 1 ≤ s) (hj : 1 ≤ j)
    (P : Family p d J n) {N : ℕ} (he : ∀ b z x, P.step N b z x = (freeze (S.B b) z).value x)
    (t : J → FExt p d s) :
    P.approx N t j = ∑ A : Finset Bool, (-1:ℂ_[p])^A.card * S.maskResult A t j := by
  let B := fun k : ℕ => freeze (S.B k) (fun i => allLift (t i)^(p^k))
  have hb : ∀ k, (B k).fits (wedge n S.m) := fun k => S.fits k
  have h := Batch.sum_forward (p:=p) hd (Nat.mul_pos hs hj) hb
  dsimp only [B] at h
  unfold Family.approx
  simp only [he]
  have hv : ∀ (X : Type) (t u : Fintype X) (f : X → ℂ_[p]), (∑ x ∈ @univ X t, f x) =
      ∑ x ∈ @univ X u, f x := by
    intro X t u f
    rw [Subsingleton.elim t u]
  refine Eq.trans (congrArg (fun a => ((p:ℂ_[p])^(d*(s*j)))⁻¹ * a)
    ((hv _ _ _ _).trans h)) ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [S.region_trace hd hs,mask_scale]
  rfl

end LocalSystem

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I H : Type} {d n : ℕ}
variable [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype J]
open scoped Kronecker

namespace Frame
variable (F : Frame p d J I) (G : Frame p d J H)

def plus : Frame p d J (I ⊕ H) where
  op b z := Matrix.fromBlocks (F.op b z) 0 0 (G.op b z)
  T := Sum.elim F.T G.T
  e := Sum.elim F.e G.e
  low := by
    rintro (i|i)
    · exact F.low i
    exact G.low i
  level := by
    rintro b (i|i) (j|j)
    · exact F.level b i j
    · exact Envelope.zero _
    · exact Envelope.zero _
    exact G.level b i j

theorem forward_plus (M : ℕ → Matrix I I ℂ_[p]) (N : ℕ → Matrix H H ℂ_[p]) (s : ℕ) :
    forward (fun i => Matrix.fromBlocks (M i) 0 0 (N i)) s =
      Matrix.fromBlocks (forward M s) 0 0 (forward N s) := by
  induction s with
  | zero =>
    rw [forward,forward,forward]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  | succ s ih =>
    rw [forward,ih,Matrix.fromBlocks_multiply,forward,forward]
    simp

theorem plus_trace {s : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (x : J → FExt p d s) (j : ℕ) :
    (((F.plus G).period s x)^j).trace =
      ((F.period s x)^j).trace + ((G.period s x)^j).trace := by
  rw [← period_rep _ hs hd,← period_rep _ hs hd,← period_rep _ hs hd]
  simp only [plus,forward_plus,Matrix.trace,Fintype.sum_sum_type,Matrix.diag_apply,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]

omit [DecidableEq I] [DecidableEq H] in
theorem plus_bound : (F.plus G).bound = F.bound * G.bound := by
  simp [bound,eulerWeight,plus,Fintype.prod_sum_type,mul_comm]

def fixed (p d : ℕ) [Fact p.Prime] (J : Type) [Fintype J] : Frame p d J Unit where
  op _ _ := 1
  T _ := 0
  e _ := 0
  low := by intro; norm_num
  level := by
    rintro b ⟨⟩ ⟨⟩
    simpa [Matrix.one_apply,charge] using (Envelope.one (p:=p) (J:=J))

theorem fixed_trace {s : ℕ} (x : J → FExt p d s) (j : ℕ) :
    (((fixed p d J).period s x)^j).trace = 1 := by
  have he (k : ℕ) : forward (fun _ => (1 : Matrix Unit Unit ℂ_[p])) k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [forward,ih,one_mul]
  simp [period,fixed,he]

theorem fixed_bound : (fixed p d J).bound = 4/3 := by
  norm_num [bound,eulerWeight,fixed,slotWeight,decay_zero]

end Frame

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

theorem four_signs [CommRing R] (f : Finset Bool → R) :
    (∑ A : Finset Bool, (-1:R)^A.card * f A) =
        (f ∅ + f univ) - (f {false} + f {true}) := by
  have h : (univ : Finset (Finset Bool)) = {∅,{false},{true},univ} := by decide
  rw [h,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [card_empty,pow_zero,one_mul,card_singleton,pow_one,neg_one_mul,card_univ,
    Fintype.card_bool,neg_sq,one_pow]
  ring

namespace LocalSystem

variable (S : LocalSystem p d J n)

def positive := (S.region ∅).plus (S.region univ)

def negative := ((S.region {false}).plus (S.region {true})).plus (Frame.fixed p d J)

def series (t : J → FExt p d s) :=
  rootSeries (S.positive.period s t) (S.negative.period s t)

theorem series_good (hd : 1 ≤ d) (hs : 1 ≤ s)
    (P : Family p d J n) {N : ℕ} (he : ∀ b z x, P.step N b z x = (freeze (S.B b) z).value x)
    (t : J → FExt p d s) : IsZeta (fun j => 1 - P.approx N t j) (S.series t) := by
  apply (rootSeries_zeta _ _).alter
  intro j hj
  rw [S.mask_formula hd hs hj P he]
  rw [four_signs (fun A => S.maskResult A t j)]
  simp only [positive,negative,Frame.plus_trace _ _ hs hd,Frame.fixed_trace,maskResult]
  ring

theorem bound_eq :
    S.positive.bound * S.negative.bound =
      (4/3) * ∏ A : Finset Bool, (S.region A).bound := by
  have h : (univ : Finset (Finset Bool)) = {∅,{false},{true},univ} := by decide
  simp only [positive,negative,Frame.plus_bound,Frame.fixed_bound]
  rw [h,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),prod_singleton]
  ring

end LocalSystem

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

def localBudget (p d : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (n : ℕ) (B : ℝ) :=
  ∀ S : LocalSystem p d J n, S.positive.bound * S.negative.bound ≤ B

def familyAP (f : ∀ s, (J → FExt p d s) → (FExt p d s)[X]) (s : ℕ) :=
  ∑ t : J → FExt p d s, ((⌊Λ (f s t)⌋:ℤ):ℂ_[p])

def LocalSystem.value (S : LocalSystem p d J n) (s : ℕ) :=
  ∑ t : J → FExt p d s, ∑ i ∈ range n, PowerSeries.coeff i (S.series t)

theorem LocalSystem.cap [NeZero d] (S : LocalSystem p d J n)
    {B : ℝ} (hB : localBudget p d J n B) :
    realCap S.value (((p:ℝ)^(7*(n:ℝ)/12))^d) (Frame.costBound J n B) := by
  have h := S.positive.aggregate_cap S.negative n
  have hl := hB S
  have he : Frame.costBound J n (S.positive.bound * S.negative.bound) ≤
      Frame.costBound J n B := by
    unfold Frame.costBound Frame.allowance
    gcongr
  exact h.mono he

theorem Family.capped [NeZero d] (P : Family p d J n)
    (f : ∀ s, (J → FExt p d s) → (FExt p d s)[X]) (hn : 1 ≤ n)
    (hf : ∀ (s : ℕ) (hs : 1 ≤ s) (t : J → FExt p d s),
      (f s t).Monic ∧ (f s t).natDegree = n ∧ P.realizes (NeZero.pos d) hs t (f s t))
    {B : ℝ} (hB : localBudget p d J n B) :
    capped (familyAP f) (((p:ℝ)^(7*(n:ℝ)/12))^d)
      ((((p:ℝ)^(7*(n:ℝ)/12))^d)^⌊Frame.costBound J n B⌋₊) := by
  choose S hS using P.system
  apply realCap.limit (Frame.radius_one p n d) (fun N => (S N).cap hB)
  intro s hs
  unfold LocalSystem.value familyAP
  refine tendsto_finsetSum _ fun t _ => ?_
  obtain ⟨hm,he,hr⟩ := hf s hs t
  have hZ (N : ℕ) := (S N).series_good (NeZero.pos d) hs P (hS N) t
  have hx := P.coeff_limit hr hm (he.symm ▸ hn) hZ
  rw [he] at hx
  exact hx

end

/- Sum the weighted contributions of the layers. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

def gainLog (u : ℝ) := - Real.log (1-u)

theorem gain_nonneg {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1) : 0 ≤ gainLog u :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hs) (sub_le_self _ hu))

theorem gain_mono {u v : ℝ} (hu : u ≤ v) (hv : v < 1) : gainLog u ≤ gainLog v :=
  neg_le_neg (Real.log_le_log (by linarith) (by linarith))

theorem gain_half : gainLog (1/2) = Real.log 2 := by
  rw [gainLog,show (1:ℝ)-1/2 = 2⁻¹ by norm_num,Real.log_inv,neg_neg]

theorem gain_lt {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1/25) : gainLog u ≤ 25/24*u := by
  have hx : 0 < 1-u := by linarith
  unfold gainLog
  have hi := Real.one_sub_inv_le_log_of_pos hx
  have he : (1-u)⁻¹ ≤ 1+25/24*u := by
    rw [inv_le_iff_one_le_mul₀ hx]
    nlinarith
  linarith

theorem gain_near_zero {t : ℝ} (h : -1/6 ≤ t) :
    gainLog (slotWeight t) ≤ Real.log 2 := by
  have hx : decay (-1/6) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (n:=6) (by norm_num) (by norm_num)
    rw [← decay_mul]
    norm_num [decay]
  rw [← gain_half]
  exact gain_mono (show decay t / 4 ≤ 1/2 by linarith [decay_antitone h]) (by norm_num)

def tailGeom (k : ℕ) := (10/9*k + 100/81:ℝ) * (1/10:ℝ)^k

theorem tailGeom_step (k : ℕ) :
    tailGeom k = ((k:ℝ)+1)*(1/10:ℝ)^k + tailGeom (k+1) := by
  unfold tailGeom
  rw [pow_succ]
  push_cast
  ring

theorem tailGeom_total (m : ℕ) :
    (∑ k ∈ range m, ((k:ℝ)+2)*(1/10:ℝ)^(k+1)) ≤ 19/81 := by
  have h : (∑ k ∈ range m, ((k:ℝ)+2)*(1/10:ℝ)^(k+1)) + tailGeom (m+1) = 19/81 := by
    induction m with
    | zero => norm_num [tailGeom]
    | succ m ih =>
      rw [sum_range_succ]
      have he := tailGeom_step (m+1)
      push_cast at he
      linarith
  have h0 : 0 ≤ tailGeom (m+1) := by unfold tailGeom; positivity
  linarith

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

def firstSlot (A : Finset Bool) : ℝ := (2/5)*(1/16:ℝ)^(2-A.card)

theorem firstSlot_pos (A : Finset Bool) : 0 < firstSlot A := by unfold firstSlot; positivity

theorem firstSlot_le (A : Finset Bool) : firstSlot A ≤ 2/5 := by
  unfold firstSlot
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem five_six : decay (5/6) ≤ 1/10 := by
  apply le_of_pow_le_pow_left₀ (n:=6) (by norm_num) (by norm_num)
  rw [← decay_mul]
  norm_num [decay,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16)]

theorem slot_layer (A : Finset Bool) (k : ℕ) :
    slotWeight (5*((k+1:ℕ):ℝ)/6 + axisCost A) ≤ firstSlot A * (1/10:ℝ)^k := by
  have ha : A.card ≤ 2 := by simpa using card_le_univ A
  have h : 5*((k+1:ℕ):ℝ)/6 + axisCost A = (5/6)*((k+1:ℕ):ℝ) + (-1) + (1*((2-A.card:ℕ):ℝ)) := by
    rw [Nat.cast_sub ha,axisCost]
    push_cast
    ring
  rw [slotWeight,h,decay_add,decay_add,decay_mul,decay_mul,decay_one]
  have hd : decay (-1) = 16 := by norm_num [decay]
  rw [hd]
  have hx := pow_le_pow_left₀ (decay_pos _).le five_six (k+1)
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (by norm_num)) (by positivity)) (by norm_num)) ?_
  rw [pow_succ,firstSlot]
  exact le_of_eq (by ring)

def layerLoss (a : ℝ) := gainLog a + 25/24*a*(19/81)

theorem layerLoss_nn {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 2/5) : 0 ≤ layerLoss a :=
  (add_nonneg (gain_nonneg ha (by linarith)) (by positivity))

theorem layerLoss_total (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 2/5) :
    (∑ k ∈ range m, ((k:ℝ)+1)*gainLog (a*(1/10:ℝ)^k)) ≤ layerLoss a := by
  cases m with
  | zero => simpa using layerLoss_nn ha h
  | succ m =>
    rw [sum_range_succ',add_comm,layerLoss]
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero,mul_one]
    refine add_le_add_right ?_ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tailGeom_total m)
      (by positivity : 0 ≤ 25/24*a))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi : a*(1/10:ℝ)^(i+1) ≤ 1/25 := by
      rw [pow_succ,← mul_assoc]
      have h1 := mul_le_of_le_one_right ha (pow_le_one₀ (by norm_num : (0:ℝ)≤1/10)
        (by norm_num) (n:=i))
      linarith
    refine (mul_le_mul_of_nonneg_left (gain_lt (by positivity) hi)
      (by positivity : 0 ≤ ((i+1:ℕ):ℝ)+1)).trans_eq ?_
    push_cast
    ring

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {n m : ℕ} {A : Finset Bool}

def layer (n m : ℕ) (A : Finset Bool) (k : ℕ) :=
  ((wedge n m).window A).filter fun v => v true = k

theorem layer_card (n m : ℕ) (A : Finset Bool) (k : ℕ) :
    (layer n m A k).card ≤ n*k+1 := by
  rw [← card_range (n*k+1)]
  apply Finset.card_le_card_of_injOn (fun v => v false)
  · intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    have h : v false ≤ n*v true := (in_window.mp h1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (by rwa [h2] at h))
  intro v hv w hw h
  ext b
  cases b with
  | false => exact h
  | true => exact (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm

def rowGain (A : Finset Bool) (v : Lattice Bool) := gainLog (slotWeight (axisHeight v + axisCost A))

theorem layer_zero (n m : ℕ) (A : Finset Bool) :
    (∑ v ∈ layer n m A 0, rowGain A v) ≤ Real.log 2 := by
  have he : ((layer n m A 0).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (layer n m A 0).card ≤ 1 by simpa using layer_card n m A 0)
  refine (sum_le_sum (g:=fun _ => Real.log 2) (fun v hv => ?_)).trans ?_
  · exact gain_near_zero (axis_low (n:=n) (m:=m) (A:=A) ⟨v,(mem_filter.mp hv).1⟩)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) he

theorem layer_succ (n m : ℕ) (A : Finset Bool) (k : ℕ) :
    (∑ v ∈ layer n m A (k+1), rowGain A v) ≤
      ((n:ℝ)+1) * (((k:ℝ)+1)*gainLog (firstSlot A*(1/10:ℝ)^k)) := by
  let a := firstSlot A*(1/10:ℝ)^k
  have h1 : a ≤ 2/5 :=
    (mul_le_of_le_one_right (firstSlot_pos A).le (pow_le_one₀ (by norm_num)
      (by norm_num))).trans (firstSlot_le A)
  have h0 : 0 ≤ a := mul_nonneg (firstSlot_pos _).le (by positivity)
  have hw : 0 ≤ gainLog a := gain_nonneg h0 (by linarith)
  refine (sum_le_sum (g:=fun _ => gainLog a) (fun v hv => ?_)).trans ?_
  · apply gain_mono _ (by linarith)
    rw [axisHeight,(mem_filter.mp hv).2]
    exact slot_layer A k
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  exact_mod_cast (show (layer n m A (k+1)).card ≤ (n+1)*(k+1) by
    exact (layer_card n m A _).trans (by nlinarith))

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

theorem layer_total (n m : ℕ) (A : Finset Bool) :
    (∑ v ∈ (wedge n m).window A, rowGain A v) ≤
      Real.log 2 + ((n:ℝ)+1) * layerLoss (firstSlot A) := by
  have h (v : Lattice Bool) (hv : v ∈ (wedge n m).window A) : v true ∈ range (m+1) := by
    have hx : v true ≤ height v :=
      single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact mem_range.mpr (Nat.lt_succ_of_le (hx.trans (in_window.mp hv).2.1))
  rw [← sum_fiberwise_of_maps_to h,sum_range_succ',add_comm]
  refine add_le_add (layer_zero n m A) ?_
  refine (sum_le_sum (s:=range m) (fun i _ => layer_succ n m A i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (layerLoss_total m (firstSlot_pos _).le (firstSlot_le _))
    (by positivity)

theorem four_losses :
    (∑ A : Finset Bool, layerLoss (firstSlot A)) ≤ Real.log 2 := by
  have h : (univ : Finset (Finset Bool)) = {∅,{false},{true},univ} := by decide
  rw [h,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have hp : 0 < (2:ℝ)*(1-1/640)*(1-1/40)*(1-1/40)*(1-2/5) := by norm_num
  have he := Real.one_sub_inv_le_log_of_pos hp
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at he
  simp only [firstSlot,card_empty,card_singleton,card_univ,Fintype.card_bool,
    show (2/5:ℝ)*(1/16:ℝ)^(2-0:ℕ) = 1/640 by norm_num,
    show (2/5:ℝ)*(1/16:ℝ)^(2-1:ℕ) = 1/40 by norm_num,
    show (2/5:ℝ)*(1/16:ℝ)^(2-2:ℕ) = 2/5 by norm_num,layerLoss,gainLog]
  linarith

theorem log_sum_le (n m : ℕ) :
    (∑ A : Finset Bool, ∑ v ∈ (wedge n m).window A, rowGain A v) ≤
      ((n:ℝ)+5)*Real.log 2 := by
  refine (sum_le_sum (fun A _ => layer_total n m A)).trans ?_
  rw [Finset.sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hc : (univ : Finset (Finset Bool)).card = 4 := by decide
  rw [hc]
  push_cast
  nlinarith [four_losses]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s j n : ℕ} [Fintype J]

namespace LocalSystem

variable (S : LocalSystem p d J n)

theorem log_region (A : Finset Bool) :
    Real.log (S.region A).bound = ∑ v ∈ (wedge n S.m).window A, rowGain A v := by
  unfold Frame.bound eulerWeight
  rw [Real.log_prod,Finset.sum_subtype ((wedge n S.m).window A) (fun _ => Iff.rfl)]
  · simp only [Real.log_inv]
    rfl
  intro i _
  exact (inv_pos.mpr (sub_pos.mpr (slot_small ((S.region A).low i)))).ne'

theorem estimate :
    S.positive.bound * S.negative.bound ≤ 64*(2:ℝ)^n := by
  have ht : 0 < ∏ A : Finset Bool, (S.region A).bound := prod_pos fun i _ => (S.region i).bound_pos
  have hw : (∏ A : Finset Bool, (S.region A).bound) ≤ (2:ℝ)^(n+5) := by
    apply (Real.log_le_log_iff ht (by positivity)).mp
    rw [Real.log_prod (fun A _ => (S.region A).bound_pos.ne'),Real.log_pow]
    simp only [S.log_region,Nat.cast_add]
    exact_mod_cast log_sum_le n S.m
  rw [S.bound_eq]
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤4/3)).trans ?_
  rw [pow_add]
  nlinarith [show 0 ≤ (2:ℝ)^n by positivity]

end LocalSystem

theorem local_budget (p d : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (n : ℕ) :
    localBudget p d J n (64 * 2^n) := fun S => S.estimate

def massCost (D n : ℕ) := (n:ℝ)^2 * (2 * 2^D * (16:ℝ)^(7*(n:ℝ)/12) * (4^n*(64 * 2^n)))

theorem massCost_nonneg (D n : ℕ) : 0 ≤ massCost D n := by
  unfold massCost
  positivity

open Polynomial

theorem Family.ap_bound [NeZero d] (P : Family p d J n)
    (f : ∀ s, (J → FExt p d s) → (FExt p d s)[X]) (hn : 1 ≤ n)
    (hf : ∀ (s : ℕ) (hs : 1 ≤ s) (t : J → FExt p d s),
      (f s t).Monic ∧ (f s t).natDegree = n ∧ P.realizes (NeZero.pos d) hs t (f s t)) :
    TgfqtShortProof.capped (familyAP f) (((p:ℝ)^(7*(n:ℝ)/12))^d)
      ((((p:ℝ)^(7*(n:ℝ)/12))^d)^⌊massCost (Fintype.card J) n⌋₊) :=
  P.capped f hn hf (local_budget _ _ _ _)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {n m D d s j : ℕ} {K L : Type} [Field K] [Field L]

def basisPoly (g a : K[X]) (u : Option (Fin D)) : K[X] :=
  match u with
  | none => g*X^D+a
  | some i => g*X^i.val

theorem basis_deg {g a : K[X]} (_hg : g.Monic) (he : g.natDegree = m) (ha : a.natDegree < m)
    (u : Option (Fin D)) : (basisPoly g a u).natDegree ≤ m+D := by
  cases u with
  | none =>
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [he,natDegree_X_pow])) (by omega))
  | some i =>
    simp only [basisPoly]
    exact natDegree_mul_le.trans (by rw [he,natDegree_X_pow]; omega)

theorem basis_eval (g a : K[X]) (b : K →+* L) (t : Fin D → L) (x : L) :
    (∑ u : Option (Fin D), ((basisPoly g a u).map b).eval x * parEval u t) =
      (g.map b * stdMon t + a.map b).eval x := by
  rw [Fintype.sum_option]
  simp only [basisPoly,parEval,stdMon,stdLow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_finsetSum,eval_C,eval_X,
    eval_pow,mul_one]
  rw [mul_add,Finset.mul_sum,add_right_comm]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

def progressionFamily (n D : ℕ) (g a : (FExt p d 1)[X]) : Family p d (Fin D) n where
  α := Option (Fin D) × Fin (n+1)
  u := univ
  c v := (basisPoly g a v.1).coeff v.2.val
  a v := v.2.val
  par v := v.1
  bound v _ := Nat.le_of_lt_succ v.2.isLt

def progressionAt (D : ℕ) (g a : (FExt p d 1)[X]) (s : ℕ) (t : Fin D → FExt p d s) :=
  g.map (fqSubfieldIncl p d s) * stdMon t + a.map (fqSubfieldIncl p d s)

theorem family_eval {g a : (FExt p d 1)[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (t : Fin D → FExt p d s) (x : FExt p d s) :
    (progressionFamily (m+D) D g a).eval t x = (progressionAt D g a s t).eval x := by
  unfold Family.eval progressionFamily progressionAt
  rw [Fintype.sum_prod_type,← basis_eval]
  refine sum_congr rfl fun u _ => ?_
  have hu : ((basisPoly g a u).map (fqSubfieldIncl p d s)).natDegree < m+D+1 := by
    rw [natDegree_map]
    exact Nat.lt_succ_of_le (basis_deg hg he ha u)
  rw [Polynomial.eval_eq_sum_range' hu x, Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [coeff_map]; ring

theorem progression_degree {g a : K[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (t : Fin D → K) :
    (g * stdMon t + a).Monic ∧ (g * stdMon t + a).natDegree = m+D := by
  obtain ⟨ht,hD⟩ := mon_stdMon t
  have hd : (g*stdMon t).natDegree = m+D := by
    rw [natDegree_mul hg.ne_zero ht.ne_zero,he,hD]
  exact ⟨(hg.mul ht).add_of_left (degree_lt_degree (by omega)),
    (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd⟩

theorem progression_realizes {g a : (FExt p d 1)[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (hd : 1 ≤ d) (hs : 1 ≤ s) (t : Fin D → FExt p d s) :
    (progressionFamily (m+D) D g a).realizes hd hs t (progressionAt D g a s t) := by
  intro j hj x
  have h : (relIncl p hd hs hj).comp (fqSubfieldIncl p d s) = fqSubfieldIncl p d (s*j) :=
    RingHom.ext fun _ => rfl
  rw [family_eval hg he ha]
  simp only [progressionAt,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,h,map_stdMon]
  rfl

theorem progression_capped [NeZero d] {g a : (FExt p d 1)[X]} (hg : g.Monic)
    (he : g.natDegree = m) (ha : a.natDegree < m) (D : ℕ) :
    let r := ((p:ℝ)^(7*((m+D:ℕ):ℝ)/12))^d
    capped (familyAP (progressionAt D g a)) r (r^⌊massCost D (m+D)⌋₊) := by
  have h := (progressionFamily (m+D) D g a).ap_bound (progressionAt D g a) (by omega)
    (fun s hs t => by
      obtain ⟨hm,hd⟩ := progression_degree (m:=m) (a:=a.map (fqSubfieldIncl p d s))
        (hg.map (fqSubfieldIncl p d s)) (by rwa [natDegree_map]) (by rwa [natDegree_map]) t
      exact ⟨hm,hd,progression_realizes hg he ha (NeZero.pos d) hs t⟩)
  rw [Fintype.card_fin] at h
  exact h

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

variable {K : Type} [Field K] [Fintype K] [CharP K p] {n m D d s : ℕ}

theorem ap_via_fq [NeZero d] [NeZero s] (e : K ≃+* FExt p d 1)
    (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    liftedAP p n g a s = ap n ((g.map e.toRingHom).map (fqSubfieldIncl p d s))
      ((a.map e.toRingHom).map (fqSubfieldIncl p d s)) := by
  let _ := Fintype.ofFinite (FiniteField.Extension K p s)
  let i := (fqSubfieldIncl p d s).comp e.toRingHom
  let _ := i.toAlgebra
  have hk : Fintype.card K = p^d := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans
      (card_fqSubfield p d 1 (NeZero.pos d) le_rfl)
  have hr : Module.finrank K (FExt p d s) = s := by
    apply Nat.pow_right_injective (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
    dsimp only
    rw [← Module.card_eq_pow_finrank,card_fqSubfield p d s (NeZero.pos d) (NeZero.pos s),pow_mul,hk]
  let f := (FiniteField.algEquivExtension K p s (FExt p d s) hr).symm
  have hi : f.toRingEquiv.toRingHom.comp (algebraMap K (FiniteField.Extension K p s)) = i :=
    RingHom.ext fun x => f.commutes x
  have he (z : K[X]) : mapEquiv f.toRingEquiv
      (z.map (algebraMap K (FiniteField.Extension K p s))) = z.map i := by
    rw [mapEquiv_apply,Polynomial.map_map]
    exact congrArg (fun r => z.map r) hi
  rw [liftedAP_pos,Polynomial.map_map,Polynomial.map_map]
  exact (ap_map_equiv f.toRingEquiv n (hg.map (algebraMap K (FiniteField.Extension K p s)))
    (a.map (algebraMap K (FiniteField.Extension K p s)))).symm.trans
      (congrArg₂ (ap n) (he g) (he a))

theorem ap_as_vector {g a : K[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) [DecidableEq K] (D : ℕ) :
    ap (m+D) g a = ((∑ t : Fin D → K, ⌊Λ (g*stdMon t+a)⌋ : ℤ) : ℝ) := by
  change (progression _ _ _).sum Λ = _
  rw [sum_translate Λ hg he ha,sum_mon_vec]
  simp only [Int.cast_sum,lambda_integer]

theorem progression_familyAP [NeZero d] [NeZero s] (e : K ≃+* FExt p d 1)
    {g : K[X]} (hg : g.Monic) (he : g.natDegree = m) (hm : 1 ≤ m) (a : K[X]) (D : ℕ) :
    (apZ p (m+D) g a s:ℂ_[p]) =
      familyAP (progressionAt D (g.map e.toRingHom) ((a % g).map e.toRingHom)) s := by
  let i := fqSubfieldIncl p d s
  let G := (g.map e.toRingHom).map i
  let A := ((a % g).map e.toRingHom).map i
  have ha : A.natDegree < m := by
    unfold A
    rw [natDegree_map,natDegree_map,← he]
    exact natDegree_mod_lt _ (by omega)
  have h1 := ap_as_vector (a:=A) (m:=m) ((hg.map e.toRingHom).map i)
    (by rwa [natDegree_map,natDegree_map]) ha D
  have h2 : liftedAP p (m+D) g a s = ap (m+D) G A := by
    rw [ap_via_fq e (m+D) hg]
    unfold G A i
    rw [Polynomial.map_mod,Polynomial.map_mod,ap_mod]
  rw [apZ,h2,h1,Int.floor_intCast,Int.cast_sum]
  unfold familyAP
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  exact congrArg (@Finset.univ (Fin D → FExt p d s)) (Subsingleton.elim _ _)

end

/- Assemble the expansion over all positive extension degrees. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K : Type} [Field K] [Fintype K] [CharP K p] {n m D d : ℕ}

theorem capped.congr {T U : ℕ → ℂ_[p]} {a b : ℝ}
    (h : capped T a b) (he : ∀ i, 1 ≤ i → U i = T i) : capped U a b := by
  obtain ⟨V,W,hv,hw⟩ := h
  exact ⟨V,W,fun i hi => by rw [he i hi]; exact hv i hi,hw⟩

theorem row_realized (p : ℕ) [Fact p.Prime] [CharP K p] {g : K[X]} (hg : g.Monic)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n) (a : K[X]) :
    rowInput p n g a ⌊massCost (n-g.natDegree) n⌋₊ := by
  obtain ⟨d,_,hc⟩ := FiniteField.card K p
  have hd : 1 ≤ (d : ℕ) := d.pos
  let _ : NeZero (d:ℕ) := ⟨by omega⟩
  let e := FiniteField.ringEquivOfCardEq (K:=K) (K':=FExt p d 1)
    (by rw [hc,card_fqSubfield p d 1 hd le_rfl,mul_one])
  let m := g.natDegree
  let D := n-m
  have he : m+D = n := Nat.add_sub_of_le hn
  have ha : (a % g).natDegree < m := natDegree_mod_lt _ (by omega)
  have hh := progression_capped (a:=(a % g).map e.toRingHom) (m:=m) (hg.map e.toRingHom)
    (by rw [natDegree_map]) (by rwa [natDegree_map]) D
  dsimp only at hh
  rw [he] at hh
  have hr : aptRadius (Fintype.card K) n = ((p:ℝ)^(7*(n:ℝ)/12))^(d:ℕ) := by
    rw [aptRadius_eq (by positivity),hc,Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _),← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      mul_comm (d:ℝ)]
  unfold rowInput
  rw [hr]
  refine hh.congr fun s hs => ?_
  let _ : NeZero s := ⟨by omega⟩
  have h := progression_familyAP (s:=s) e hg (rfl : g.natDegree = m) hm a D
  rw [he] at h
  exact h

def totalMass (D n : ℕ) := 2 * ((56:ℝ)*(⌊massCost D n⌋₊ + ⌊massCost D n⌋₊ : ℕ)+1)

theorem pair_mass (p : ℕ) [Fact p.Prime] [CharP K p] {g a b : K[X]}
    (hg : g.Monic) (hsq : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n) (hn2 : 2 ≤ n)
    (hq : (2:ℝ)^24 < Fintype.card K) :
    expansion (fun s => liftedAP p n g a s - liftedAP p n g b s)
      (totalMass (n-g.natDegree) n) :=
  ap_mass p hg hsq ha hb hm hn hn2 hq (row_realized p hg hm hn a) (row_realized p hg hm hn b)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {D n : ℕ} {q : ℝ}

theorem square_budget (h : n ≤ 3*D) :
    (n:ℝ)^2 ≤ 2601 * (9/8:ℝ)^D := by
  have hn : (n:ℝ) ≤ 3*D := by exact_mod_cast h
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/17 by norm_num) D
  rw [show (1:ℝ)+1/17 = 18/17 by norm_num] at hb
  have ht : (n:ℝ) ≤ 51*(18/17:ℝ)^D := by linarith
  calc
    _ ≤ (51*(18/17:ℝ)^D)^2 := pow_le_pow_left₀ (by positivity) ht _
    _ = 2601*((18/17:ℝ)^2)^D := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm D]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

theorem cost_exact (n D : ℕ) :
    massCost D n = 128*(n:ℝ)^2*(2:ℝ)^((D:ℝ)+16*n/3) := by
  have he : (16:ℝ)^(7*(n:ℝ)/12) = (2:ℝ)^((7:ℝ)*n/3) := by
    rw [show (16:ℝ) = 2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    congr 1
    push_cast
    ring
  unfold massCost
  rw [he, show (4:ℝ) = 2^2 by norm_num,← pow_mul,← Real.rpow_natCast (2:ℝ) D,
    ← Real.rpow_natCast (2:ℝ) (2*n),← Real.rpow_natCast (2:ℝ) n]
  have hx : (D:ℝ)+16*n/3 = D+7*(n:ℝ)/3 + ((2*n:ℕ):ℝ)+n := by push_cast; ring
  rw [hx,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  ring

theorem cost_budget (h : 49*n ≤ 100*D) :
    massCost D n ≤ 332928*(4608:ℝ)^D := by
  have hn : 16*n ≤ 33*D := by omega
  have he : (D:ℝ)+16*n/3 ≤ ((12*D:ℕ):ℝ) := by
    have hi : 16*(n:ℝ) ≤ 33*D := by exact_mod_cast hn
    push_cast
    linarith
  rw [cost_exact]
  have hx := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) he
  rw [Real.rpow_natCast,pow_mul] at hx
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (square_budget (n:=n) (D:=D) (by omega)) (by norm_num : (0:ℝ)≤128)) hx
      (by positivity) (by positivity)) ?_
  rw [show (4608:ℝ) = (9/8)*2^12 by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem total_budget (h : 49*n ≤ 100*D) :
    totalMass D n ≤ 75000000*(4608:ℝ)^D := by
  have hc := (Nat.floor_le (massCost_nonneg D n)).trans (cost_budget h)
  unfold totalMass
  rw [Nat.cast_add]
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 4608 by norm_num) (n:=D)]

end

/- Pass from an all-times bound to a uniform estimate at time one. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {q : ℝ} {n D : ℕ}

omit [Fact p.Prime] in
theorem total_absorb (hp : p.Prime) (ho : Odd p) (h : (600*Real.exp 1*p : ℝ)^2 < q)
    (hD : 49*n ≤ 100*D) :
    totalMass D n * radius q D ≤ 75000000 * Real.sqrt q * q ^ ((1-saving q p)*(D:ℝ)) := by
  have hq := zero_lt_one.trans (saving_bounds hp ho h).1
  rw [radius_eq hq,Real.rpow_mul_natCast hq.le]
  calc
    _ ≤ (75000000*(4608:ℝ)^D) * (Real.sqrt q * (Real.sqrt q)^D) :=
      mul_le_mul_of_nonneg_right (total_budget hD) (by positivity)
    _ = 75000000 * Real.sqrt q * (4608 * Real.sqrt q)^D := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (target_base hp ho h) D) (by positivity)

omit [Fact p.Prime] in
theorem q_large (hp : p.Prime) (ho : Odd p) (h : (600*Real.exp 1*p : ℝ)^2 < q) :
    (2:ℝ)^24 < q := by
  nlinarith [base_lower hp ho]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]

theorem pair_of_growth (p : ℕ) [Fact p.Prime] [CharP K p] (ho : Odd p)
    (h : (600*Real.exp 1*p : ℝ)^2 < Fintype.card K) {g a b : K[X]}
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ 101*n/200) (hg : g.Monic)
    (hs : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hw : weakInput p n g a b) :
    |ap n g a - ap n g b| ≤ 75000000 * Real.sqrt (Fintype.card K) *
      (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-g.natDegree:ℕ):ℝ)) := by
  have hp := Fact.out (p:=p.Prime)
  obtain ⟨C,hC,hR⟩ := hw
  obtain ⟨hn2,hglt,_,hD,_⟩ := degree_window hm hn
  have ht := pair_mass p hg hs ha hb hm hglt.le hn2 (q_large hp ho h)
  have hr : 0 < radius (Fintype.card K) (n-g.natDegree) := Real.rpow_pos_of_pos (by positivity) _
  have hy := ht.apply_poles hC hr hR
  rw [liftedAP_one _ _ hg,liftedAP_one _ _ hg] at hy
  exact hy.trans (total_absorb hp ho h hD)

end

end

end TgfqtShortProof
