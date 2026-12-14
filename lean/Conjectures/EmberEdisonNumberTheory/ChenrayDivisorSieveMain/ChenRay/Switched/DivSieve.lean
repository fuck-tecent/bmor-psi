import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.RealMoments
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness_P01

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Switched.DivSieve (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2.FiniteSlabs Finset

theorem Ea_add (F G : List ℕ → ℝ) : ∀ ε k (L : List PItem) acc,
    Ea (fun a => F a + G a) ε k L acc = Ea F ε k L acc + Ea G ε k L acc
  | ε, k, [], acc => by cases ε <;> rfl
  | true, k, y :: L, acc => by
    simp only [Ea, Ea_add F G _ _ L]
    have : ∀ c : ℕ × ℝ, (if 3 * (c.1 : ℤ) < k then c.2 * (Ea F false (k - c.1) L (y.p :: acc) +
        Ea G false (k - c.1) L (y.p :: acc)) else 0) =
        (if 3 * (c.1 : ℤ) < k then c.2 * Ea F false (k - c.1) L (y.p :: acc) else 0) +
        (if 3 * (c.1 : ℤ) < k then c.2 * Ea G false (k - c.1) L (y.p :: acc) else 0) := by
      intro c; split_ifs <;> ring
    simp only [this, psum_add]; ring
  | false, k, y :: L, acc => by
    simp only [Ea, Ea_add F G _ _ L]
    have : ∀ c : ℕ × ℝ, c.2 * (Ea F true (k - c.1) L (y.p :: acc) +
        Ea G true (k - c.1) L (y.p :: acc)) =
        c.2 * Ea F true (k - c.1) L (y.p :: acc) + c.2 * Ea G true (k - c.1) L (y.p :: acc) := by
      intro c; ring
    simp only [this, psum_add]; ring

theorem Ea_smul (a : ℝ) (F : List ℕ → ℝ) : ∀ ε k (L : List PItem) acc,
    Ea (fun l => a * F l) ε k L acc = a * Ea F ε k L acc
  | ε, k, [], acc => by cases ε <;> rfl
  | true, k, y :: L, acc => by
    simp only [Ea, Ea_smul a F _ _ L]
    have : ∀ c : ℕ × ℝ, (if 3 * (c.1 : ℤ) < k then c.2 * (a * Ea F false (k - c.1) L (y.p :: acc))
        else 0) = a * (if 3 * (c.1 : ℤ) < k then c.2 * Ea F false (k - c.1) L (y.p :: acc)
        else 0) := by
      intro c; split_ifs <;> ring
    simp only [this, psum_mul_left]; ring
  | false, k, y :: L, acc => by
    simp only [Ea, Ea_smul a F _ _ L]
    have : ∀ c : ℕ × ℝ, c.2 * (a * Ea F true (k - c.1) L (y.p :: acc)) =
        a * (c.2 * Ea F true (k - c.1) L (y.p :: acc)) := by
      intro c; ring
    simp only [this, psum_mul_left]; ring

theorem Ea_sum {ι : Type*} (s : Finset ι) (F : ι → List ℕ → ℝ) (ε : Bool) (k : ℤ)
    (L : List PItem) (acc : List ℕ) :
    Ea (fun a => ∑ i ∈ s, F i a) ε k L acc = ∑ i ∈ s, Ea (F i) ε k L acc := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := Ea_smul 0 (fun _ => 0) ε k L acc
    simpa using this
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [Ea_add (F i) (fun a => ∑ i ∈ s, F i a), ih]

theorem Ex_congr_sub {F G : List ℕ → ℝ} : ∀ (L : List PItem) acc,
    (∀ S : List ℕ, S.Sublist (L.map PItem.p) → F (S.reverse ++ acc) = G (S.reverse ++ acc)) →
    ∀ ε k, Ex F ε k L acc = Ex G ε k L acc
  | [], acc, h, ε, k => by
    have := h [] (List.Sublist.slnil); cases ε <;> simpa [Ex] using this
  | y :: L, acc, h, ε, k => by
    have h1 : ∀ S : List ℕ, S.Sublist (L.map PItem.p) → F (S.reverse ++ acc) = G (S.reverse ++ acc) :=
      fun S hS => h S (hS.cons _)
    have h2 : ∀ S : List ℕ, S.Sublist (L.map PItem.p) →
        F (S.reverse ++ y.p :: acc) = G (S.reverse ++ y.p :: acc) := fun S hS => by
      have := h (y.p :: S) (hS.cons_cons _)
      simpa using this
    cases ε <;> simp only [Ex, Ex_congr_sub L acc h1, Ex_congr_sub L (y.p :: acc) h2]

theorem Ea_congr_sub {F G : List ℕ → ℝ} : ∀ (L : List PItem) acc,
    (∀ S : List ℕ, S.Sublist (L.map PItem.p) → F (S.reverse ++ acc) = G (S.reverse ++ acc)) →
    ∀ ε k, Ea F ε k L acc = Ea G ε k L acc
  | [], acc, h, ε, k => by
    have := h [] (List.Sublist.slnil); cases ε <;> simpa [Ea] using this
  | y :: L, acc, h, ε, k => by
    have h1 : ∀ S : List ℕ, S.Sublist (L.map PItem.p) → F (S.reverse ++ acc) = G (S.reverse ++ acc) :=
      fun S hS => h S (hS.cons _)
    have h2 : ∀ S : List ℕ, S.Sublist (L.map PItem.p) →
        F (S.reverse ++ y.p :: acc) = G (S.reverse ++ y.p :: acc) := fun S hS => by
      have := h (y.p :: S) (hS.cons_cons _)
      simpa using this
    cases ε <;> simp only [Ea, Ea_congr_sub L acc h1, Ea_congr_sub L (y.p :: acc) h2]

def DPrimes (S : List ℕ) : Prop := S.Nodup ∧ ∀ p ∈ S, p.Prime

lemma DPrimes.of_sublist {S T : List ℕ} (h : DPrimes T) (hs : S.Sublist T) : DPrimes S :=
  ⟨h.1.sublist hs, fun p hp => h.2 p (hs.subset hp)⟩

lemma DPrimes.reverse {S : List ℕ} (h : DPrimes S) : DPrimes S.reverse :=
  ⟨List.nodup_reverse.2 h.1, fun p hp => h.2 p (List.mem_reverse.1 hp)⟩

lemma coprime_prod_of_not_mem {p : ℕ} (hp : p.Prime) :
    ∀ {S : List ℕ}, (∀ q ∈ S, q.Prime) → p ∉ S → Nat.Coprime p S.prod
  | [], _, _ => by simp
  | q :: S, hS, hpS => by
    simp only [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (coprime_prod_of_not_mem hp (fun r hr => hS r (by simp [hr]))
      (fun h => hpS (by simp [h])))
    exact (Nat.coprime_primes hp (hS q (by simp))).2 (fun h => hpS (by simp [h]))

lemma dvd_prod_iff {p : ℕ} (hp : p.Prime) : ∀ {S : List ℕ}, (∀ q ∈ S, q.Prime) →
    (p ∣ S.prod ↔ p ∈ S)
  | [], _ => by simp [hp.one_lt.ne']
  | q :: S, hS => by
    simp only [List.prod_cons, List.mem_cons]
    rw [hp.dvd_mul, dvd_prod_iff hp (fun r hr => hS r (by simp [hr])),
      Nat.prime_dvd_prime_iff_eq hp (hS q (by simp))]

lemma prodg_ind_eq (n : ℕ) : ∀ {S : List ℕ}, DPrimes S →
    prodg (fun p => if p ∣ n then (1 : ℝ) else 0) S = if S.prod ∣ n then 1 else 0
  | [], _ => by simp [prodg]
  | p :: S, h => by
    have hS : DPrimes S := h.of_sublist (List.sublist_cons_self _ _)
    have hp : p.Prime := h.2 p (by simp)
    have hpS : p ∉ S := (List.nodup_cons.1 h.1).1
    have hcop := coprime_prod_of_not_mem hp hS.2 hpS
    have ih := prodg_ind_eq n hS
    have key : p * S.prod ∣ n ↔ p ∣ n ∧ S.prod ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [prodg, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    by_cases h1 : p ∣ n <;> by_cases h2 : S.prod ∣ n <;> simp [h1, h2, key]

lemma prodg_uw_eq (k : ℕ) (S : List ℕ) :
    prodg (uw k) S = (S.prod : ℝ) ^ (-((k : ℝ) / 2)) := by
  induction S with
  | nil => simp [prodg]
  | cons p S ih =>
    simp only [prodg, List.map_cons, List.prod_cons, Nat.cast_mul] at ih ⊢
    rw [ih, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; rfl

noncomputable def phiL (S : List ℕ) : ℝ := (S.map fun p : ℕ => ((p : ℝ) - 1)).prod

lemma totient_prod_eq : ∀ {S : List ℕ}, DPrimes S → ((Nat.totient S.prod : ℕ) : ℝ) = phiL S
  | [], _ => by simp [phiL]
  | p :: S, h => by
    have hS : DPrimes S := h.of_sublist (List.sublist_cons_self _ _)
    have hp : p.Prime := h.2 p (by simp)
    have hcop := coprime_prod_of_not_mem hp hS.2 (List.nodup_cons.1 h.1).1
    have ih := totient_prod_eq hS
    simp only [phiL, List.prod_cons, List.map_cons] at ih ⊢
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, ih,
      Nat.cast_sub hp.one_le, Nat.cast_one]

noncomputable def gq (q p : ℕ) : ℝ := if p = q then 0 else 1 / ((p : ℝ) - 1)

lemma prodg_gq_mem (q : ℕ) (S : List ℕ) :
    prodg (gq q) S = if q ∈ S then 0 else 1 / phiL S := by
  induction S with
  | nil => simp [prodg, phiL]
  | cons p S ih =>
    simp only [prodg, phiL, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    by_cases hqp : p = q
    · subst hqp; simp [gq]
    · have hqp' : q ≠ p := Ne.symm hqp
      by_cases hqS : q ∈ S
      · simp [hqS]
      · simp only [gq, hqp, hqS, List.mem_cons, hqp', false_or, if_false]
        rw [one_div_mul_one_div]

lemma prodg_gq_eq (q : ℕ) (hq : q.Prime) {S : List ℕ} (h : DPrimes S) :
    prodg (gq q) S = if q ∣ S.prod then 0 else totientInv S.prod := by
  rw [prodg_gq_mem]
  have hd : q ∣ S.prod ↔ q ∈ S := dvd_prod_iff hq h.2
  by_cases hqS : q ∈ S
  · simp [hqS, hd]
  · simp only [hqS, if_false, hd, totientInv, totient_prod_eq h]

structure PrimeList (N : ℕ) (L : List PItem) : Prop where
  nodup : (L.map PItem.p).Nodup
  prime : ∀ y ∈ L, y.p.Prime
  three : ∀ y ∈ L, 3 ≤ y.p
  ndvd : ∀ y ∈ L, ¬ y.p ∣ N

def Pprod (L : List PItem) : ℕ := (L.map PItem.p).prod

variable {N : ℕ} {L : List PItem}

lemma PrimeList.dprimes (h : PrimeList N L) : DPrimes (L.map PItem.p) :=
  ⟨h.nodup, fun p hp => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp; exact h.prime y hy⟩

lemma PrimeList.sub (h : PrimeList N L) {S : List ℕ} (hS : S.Sublist (L.map PItem.p)) :
    DPrimes S.reverse := (h.dprimes.of_sublist hS).reverse

lemma Pprod_pos (h : PrimeList N L) : 0 < Pprod L :=
  List.prod_pos fun p hp => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp; exact (h.prime y hy).pos

lemma sub_prod_dvd {S : List ℕ} (hS : S.Sublist (L.map PItem.p)) : S.reverse.prod ∣ Pprod L := by
  rw [List.prod_reverse]; exact hS.prod_dvd_prod

lemma sub_prod_mem (h : PrimeList N L) {S : List ℕ} (hS : S.Sublist (L.map PItem.p)) :
    S.reverse.prod ∈ (Pprod L).divisors :=
  Nat.mem_divisors.2 ⟨sub_prod_dvd hS, (Pprod_pos h).ne'⟩

lemma sum_ind_eq {d0 : ℕ} (hd0 : d0 ∈ (Pprod L).divisors) (f : ℕ → ℝ) :
    ∑ d ∈ (Pprod L).divisors, (if d0 = d then (1 : ℝ) else 0) * f d = f d0 := by
  rw [Finset.sum_eq_single d0]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd hd0 h

noncomputable def wtOf (k : ℤ) (L : List PItem) (d : ℕ) : ℝ :=
  Ex (fun S => if S.prod = d then 1 else 0) true k L []

noncomputable def toSieve (h : PrimeList N L) (k : ℤ) : FinDivSieve N where
  supp := (Pprod L).divisors
  wt := wtOf k L
  hodd d hd := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    refine Odd.of_dvd_nat ?_ hdvd
    unfold Pprod
    refine List.prod_induction (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one ?_
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact (h.prime y hy).odd_of_ne_two (by have := h.three y hy; omega)
  hcop d hd := by
    refine Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hd) ?_
    unfold Pprod
    refine Nat.coprime_list_prod_right_iff.2 fun p hp => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (h.prime y hy)).2 (h.ndvd y hy))
  hpos d hd := Nat.pos_of_mem_divisors hd

theorem sum_wt_mul (h : PrimeList N L) (k : ℤ) (f : ℕ → ℝ) :
    ∑ d ∈ (Pprod L).divisors, wtOf k L d * f d = Ex (fun S => f S.prod) true k L [] := by
  unfold wtOf
  have hsm : ∀ d, Ex (fun S => if S.prod = d then (1 : ℝ) else 0) true k L [] * f d =
      Ex (fun S => (if S.prod = d then (1 : ℝ) else 0) * f d) true k L [] := fun d => by
    rw [mul_comm, ← Ex_smul]; congr 1; funext S; ring
  simp only [hsm]
  rw [← Ex_sum]
  refine Ex_congr_sub L [] (fun S hS => ?_) true k
  simp only [List.append_nil]
  exact sum_ind_eq (sub_prod_mem h hS) f

theorem toSieve_eval (h : PrimeList N L) (k : ℤ) (n : ℕ) :
    (toSieve h k).eval n = Ex (prodg fun p => if p ∣ n then 1 else 0) true k L [] := by
  unfold FinDivSieve.eval
  rw [show (toSieve h k).supp = (Pprod L).divisors from rfl,
    show (toSieve h k).wt = wtOf k L from rfl, sum_wt_mul h k]
  refine Ex_congr_sub L [] (fun S hS => ?_) true k
  simp only [List.append_nil]
  exact (prodg_ind_eq n (h.sub hS)).symm

theorem toSieve_upper (h : PrimeList N L) (hP : Prob L) (k : ℤ) {P : Finset ℕ}
    (hLP : ∀ y ∈ L, y.p ∈ P) (n : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) ≤ (toSieve h k).eval n := by
  rw [toSieve_eval]
  refine le_trans ?_ (sieve_property hP n k).1
  by_cases h1 : ∀ p ∈ P, ¬ p ∣ n
  · rw [if_pos h1, if_pos fun y hy => h1 _ (hLP y hy)]
  · rw [if_neg h1]; split_ifs <;> norm_num

theorem toSieve_primesIn (h : PrimeList N L) (k : ℤ) {P : Finset ℕ}
    (hLP : ∀ y ∈ L, y.p ∈ P) : (toSieve h k).primesIn P := by
  intro d hd p hp hpd
  have hpP : p ∣ Pprod L := dvd_trans hpd (Nat.dvd_of_mem_divisors hd)
  rw [Pprod, dvd_prod_iff hp h.dprimes.2] at hpP
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hpP
  exact hLP y hy

lemma sqfree_prod : ∀ {S : List ℕ}, DPrimes S → Squarefree S.prod
  | [], _ => by simp
  | p :: S, h => by
    have hS : DPrimes S := h.of_sublist (List.sublist_cons_self _ _)
    have hp : p.Prime := h.2 p (by simp)
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    exact ⟨coprime_prod_of_not_mem hp hS.2 (List.nodup_cons.1 h.1).1, hp.prime.squarefree,
      sqfree_prod hS⟩

theorem toSieve_sqfree (h : PrimeList N L) (k : ℤ) : (toSieve h k).sqfreeSupp :=
  fun _ hd => Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) (sqfree_prod h.dprimes)

theorem toSieve_mom (h : PrimeList N L) (hP : PNN L) (k' : ℕ) (kk : ℤ) :
    ∑ d ∈ (toSieve h kk).supp, |(toSieve h kk).wt d| * (d : ℝ) ^ (-((k' : ℝ) / 2)) ≤
      M true kk (L.map (scale (uw k'))) := by
  show ∑ d ∈ (Pprod L).divisors, |wtOf kk L d| * (d : ℝ) ^ (-((k' : ℝ) / 2)) ≤ _
  have h1 : ∀ d ∈ (Pprod L).divisors, |wtOf kk L d| * (d : ℝ) ^ (-((k' : ℝ) / 2)) ≤
      Ea (fun S => (if S.prod = d then (1 : ℝ) else 0) * (d : ℝ) ^ (-((k' : ℝ) / 2)))
        true kk L [] := fun d _ => by
    have e := Ea_smul ((d : ℝ) ^ (-((k' : ℝ) / 2))) (fun S => if S.prod = d then (1 : ℝ) else 0)
      true kk L []
    have e' : Ea (fun S => (if S.prod = d then (1 : ℝ) else 0) * (d : ℝ) ^ (-((k' : ℝ) / 2)))
        true kk L [] = Ea (fun S => (d : ℝ) ^ (-((k' : ℝ) / 2)) *
          (if S.prod = d then (1 : ℝ) else 0)) true kk L [] := by
      congr 1; funext S; ring
    rw [e', e, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine (abs_Ex_le _ hP true kk []).trans (le_of_eq ?_)
    congr 1; funext S; split_ifs <;> simp
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Ea_sum, ← Ea_uw_eq]
  refine Ea_congr_sub L [] (fun S hS => ?_) true kk
  simp only [List.append_nil]
  rw [sum_ind_eq (sub_prod_mem h hS) (fun d : ℕ => (d : ℝ) ^ (-((k' : ℝ) / 2))), prodg_uw_eq]

theorem toSieve_mom0 (h : PrimeList N L) (hP : PNN L) (kk : ℤ) :
    ∑ d ∈ (toSieve h kk).supp, |(toSieve h kk).wt d| ≤ M true kk (L.map (scale (uw 0))) := by
  refine le_trans (le_of_eq ?_) (toSieve_mom h hP 0 kk)
  refine Finset.sum_congr rfl fun d _ => ?_
  simp

theorem toSieve_momH (h : PrimeList N L) (hP : PNN L) (kk : ℤ) :
    ∑ d ∈ (toSieve h kk).supp, |(toSieve h kk).wt d| / Real.sqrt (d : ℝ) ≤
      M true kk (L.map (scale (uw 1))) := by
  refine le_trans (le_of_eq ?_) (toSieve_mom h hP 1 kk)
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
  norm_num

theorem toSieve_mom1 (h : PrimeList N L) (hP : PNN L) (kk : ℤ) :
    ∑ d ∈ (toSieve h kk).supp, |(toSieve h kk).wt d| / (d : ℝ) ≤
      M true kk (L.map (scale (uw 2))) := by
  refine le_trans (le_of_eq ?_) (toSieve_mom h hP 2 kk)
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [div_eq_mul_inv]
  norm_num [Real.rpow_neg_one]

theorem M_sublist {A B : List Item} (hAB : A.Sublist B) (hN : ∀ x ∈ B, NN x) :
    ∀ ε k, M ε k A ≤ M ε k B := by
  induction hAB with
  | slnil => intro ε k; exact le_rfl
  | cons x h ih =>
    intro ε k
    have hNt : ∀ y ∈ _, NN y := fun y hy => hN y (List.mem_cons_of_mem _ hy)
    refine (ih hNt ε k).trans ?_
    have hM := M_nonneg hNt
    have hx : NN x := hN x (by simp)
    cases ε
    · simp only [M]
      exact le_add_of_nonneg_right (psum_nonneg fun c hc => mul_nonneg (hx c hc) (hM _ _))
    · simp only [M]
      refine le_add_of_nonneg_right (psum_nonneg fun c hc => ?_)
      split_ifs
      · exact mul_nonneg (hx c hc) (hM _ _)
      · exact le_rfl
  | cons_cons x h ih =>
    intro ε k
    have hNt : ∀ y ∈ _, NN y := fun y hy => hN y (List.mem_cons_of_mem _ hy)
    have hx : NN x := hN x (by simp)
    cases ε
    · simp only [M]
      exact add_le_add (ih hNt _ _)
        (psum_le fun c hc => mul_le_mul_of_nonneg_left (ih hNt _ _) (hx c hc))
    · simp only [M]
      refine add_le_add (ih hNt _ _) (psum_le fun c hc => ?_)
      split_ifs
      · exact mul_le_mul_of_nonneg_left (ih hNt _ _) (hx c hc)
      · exact le_rfl

theorem toSieve_mainNotDvd (h : PrimeList N L) (kk : ℤ) {q : ℕ} (hq : q.Prime) :
    (toSieve h kk).mainNotDvd q = W true kk (L.map (scale (gq q))) := by
  unfold FinDivSieve.mainNotDvd
  rw [show (toSieve h kk).supp = (Pprod L).divisors from rfl,
    show (toSieve h kk).wt = wtOf kk L from rfl,
    sum_wt_mul h kk (fun d => if q ∣ d then 0 else totientInv d)]
  have : Ex (fun S => if q ∣ S.prod then 0 else totientInv S.prod) true kk L [] =
      Ex (prodg (gq q)) true kk L [] := by
    refine Ex_congr_sub L [] (fun S hS => ?_) true kk
    simp only [List.append_nil]
    exact (prodg_gq_eq q hq (h.sub hS)).symm
  rw [this, Ex_mul]
  simp [prodg]

noncomputable def g1 (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

lemma map_scale_congr {f g : ℕ → ℝ} (hfg : ∀ y ∈ L, f y.p = g y.p) :
    L.map (scale f) = L.map (scale g) :=
  List.map_congr_left fun y hy => by simp [scale, hfg y hy]

theorem toSieve_mainNotDvd_of_not_mem (h : PrimeList N L) (kk : ℤ) {q : ℕ} (hq : q.Prime)
    (hqL : ∀ y ∈ L, y.p ≠ q) :
    (toSieve h kk).mainNotDvd q = W true kk (L.map (scale g1)) := by
  rw [toSieve_mainNotDvd h kk hq]
  exact congrArg _ (map_scale_congr (fun y hy => by simp [gq, g1, hqL y hy]))

theorem toSieve_main (h : PrimeList N L) (kk : ℤ) :
    (toSieve h kk).main = W true kk (L.map (scale g1)) := by
  rw [← toSieve_mainNotDvd_of_not_mem h kk Nat.prime_two (fun y hy => by
    have := h.three y hy; omega)]
  unfold FinDivSieve.main FinDivSieve.mainNotDvd
  refine Finset.sum_congr rfl fun d hd => ?_
  have hodd := (toSieve h kk).hodd d hd
  rw [if_neg (fun h2 => by rcases hodd with ⟨m, rfl⟩; omega)]

end ChenRay.Switched
