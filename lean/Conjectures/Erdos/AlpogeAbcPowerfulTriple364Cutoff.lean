import Mathlib

open scoped BigOperators

namespace Conjectures.Erdos.AlpogeAbcPowerfulTriple364CutoffAux

lemma prod_id_sq (S : Finset ℕ) :
    (∏ p ∈ S, p) ^ 2 = ∏ p ∈ S, p ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    ring

lemma prod_sq_dvd {m : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ^ 2 ∣ m) :
    (∏ p ∈ S, p ^ 2) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    have hq_p : Nat.Prime q := hprime q (Finset.mem_insert_self q T)
    have hq_d : q ^ 2 ∣ m := hdvd q (Finset.mem_insert_self q T)
    have hT_d : (∏ p ∈ T, p ^ 2) ∣ m :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
         (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime (q ^ 2) (∏ p ∈ T, p ^ 2) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hp_p : Nat.Prime p := hprime p (Finset.mem_insert_of_mem hp)
      have hne : q ≠ p := fun heq => hq (heq ▸ hp)
      have hqp : Nat.Coprime q p := (Nat.coprime_primes hq_p hp_p).mpr hne
      exact hqp.pow 2 2
    exact hcop.mul_dvd_of_dvd_of_dvd hq_d hT_d

lemma rad_sq_le_of_powerful {m : ℕ} (hm : 0 < m)
    (hpow : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m) :
    (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m := by
  rw [prod_id_sq]
  exact Nat.le_of_dvd hm
    (prod_sq_dvd m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) hpow)

lemma prod_one_le (S : Finset ℕ) (h1 : ∀ x ∈ S, 1 ≤ x) :
    1 ≤ ∏ x ∈ S, x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ a := h1 a (Finset.mem_insert_self a T)
    have hT1 : 1 ≤ ∏ x ∈ T, x := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

lemma prod_le_of_subset_one_le (A B : Finset ℕ)
    (hsub : A ⊆ B) (h1 : ∀ x ∈ B, 1 ≤ x) :
    (∏ x ∈ A, x) ≤ ∏ x ∈ B, x := by
  classical
  have hsplit : (∏ x ∈ B, x) =
      (∏ x ∈ B.filter (fun x => x ∈ A), x) *
      (∏ x ∈ B.filter (fun x => x ∉ A), x) := by
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ hA hnA => hnA hA)]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ A <;> simp [hx]
  have hfilt : B.filter (fun x => x ∈ A) = A := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [hsplit, hfilt]
  have hrem : 1 ≤ ∏ x ∈ B.filter (fun x => x ∉ A), x :=
    prod_one_le _ (fun x hx => h1 x (Finset.mem_of_mem_filter x hx))
  exact Nat.le_mul_of_pos_right _ (by omega)

lemma prod_union_le (U V : Finset ℕ) (hU : ∀ x ∈ U, 1 ≤ x) :
    (∏ x ∈ U ∪ V, x) ≤ (∏ x ∈ U, x) * (∏ x ∈ V, x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U' ha ih =>
    rw [Finset.insert_union, Finset.prod_insert ha]
    have ha1 : 1 ≤ a := hU a (Finset.mem_insert_self a U')
    have ih' : (∏ x ∈ U' ∪ V, x) ≤ (∏ x ∈ U', x) * (∏ x ∈ V, x) :=
      ih (fun x hx => hU x (Finset.mem_insert_of_mem hx))
    by_cases hmem : a ∈ U' ∪ V
    · rw [Finset.insert_eq_of_mem hmem]
      calc (∏ x ∈ U' ∪ V, x)
          ≤ (∏ x ∈ U', x) * (∏ x ∈ V, x) := ih'
        _ ≤ a * ((∏ x ∈ U', x) * (∏ x ∈ V, x)) := Nat.le_mul_of_pos_left _ (by omega)
        _ = a * (∏ x ∈ U', x) * (∏ x ∈ V, x) := (Nat.mul_assoc _ _ _).symm
    · rw [Finset.prod_insert hmem, Nat.mul_assoc]
      exact Nat.mul_le_mul_left a ih'

lemma pow_le_pow_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (k : ℕ) :
    u ^ k ≤ v ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have hvm : 0 ≤ v ^ m := pow_nonneg (le_trans hu huv) m
    exact mul_le_mul ih huv hu hvm

lemma main_aux (K : ℕ)
    (habc3 : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ (Nat.cast K : ℝ) *
        (Nat.cast (∏ p ∈ Nat.primeFactors (a * b * c), p) : ℝ) ^ (1 + 1 / (((3 : ℕ) : ℝ) + 1)))
    (n : ℕ) (hn : 0 < n)
    (hp0 : ∀ p ∈ n.primeFactors, p ^ 2 ∣ n)
    (hp1 : ∀ p ∈ (n + 1).primeFactors, p ^ 2 ∣ n + 1)
    (hp2 : ∀ p ∈ (n + 2).primeFactors, p ^ 2 ∣ n + 2) :
    n + 1 ≤ K ^ 8 := by
  let S : Finset ℕ := Nat.primeFactors (1 * (n * (n + 2)) * ((n + 1) ^ 2))
  let R : ℕ := ∏ p ∈ S, p
  have hb_pos : 0 < n * (n + 2) := Nat.mul_pos hn (by omega)
  have hsum : 1 + n * (n + 2) = (n + 1) ^ 2 := by ring
  have habc_inst : (((n + 1) ^ 2 : ℕ) : ℝ) ≤
      (Nat.cast K : ℝ) *
        (Nat.cast R : ℝ) ^ (1 + 1 / (((3 : ℕ) : ℝ) + 1)) :=
    habc3 1 (n * (n + 2)) ((n + 1) ^ 2) (by omega) hb_pos (Nat.coprime_one_left _) hsum
  have hexp_eq : (1 : ℝ) + 1 / (((3 : ℕ) : ℝ) + 1) = 5 / 4 := by norm_num
  rw [hexp_eq] at habc_inst
  have hS_sub : S ⊆ (n.primeFactors ∪ (n + 1).primeFactors) ∪ (n + 2).primeFactors := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd0 : p ∣ 1 * (n * (n + 2)) * ((n + 1) ^ 2) := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hdvd0
    rcases hp_prime.dvd_mul.mp hdvd0 with h12 | hsq
    · rcases hp_prime.dvd_mul.mp h12 with hdn | hdn2
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hdn, by omega⟩))
      · exact Finset.mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨hp_prime, hdn2, by omega⟩)
    · have hdn1 : p ∣ n + 1 := hp_prime.dvd_of_dvd_pow hsq
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hdn1, by omega⟩))
  have hU_one : ∀ x ∈ (n.primeFactors ∪ (n + 1).primeFactors) ∪ (n + 2).primeFactors, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact (Nat.prime_of_mem_primeFactors h0).pos
      · exact (Nat.prime_of_mem_primeFactors h1).pos
    · exact (Nat.prime_of_mem_primeFactors h2).pos
  have h01_one : ∀ x ∈ n.primeFactors ∪ (n + 1).primeFactors, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h0 | h1
    · exact (Nat.prime_of_mem_primeFactors h0).pos
    · exact (Nat.prime_of_mem_primeFactors h1).pos
  have h0_one : ∀ x ∈ n.primeFactors, 1 ≤ x :=
    fun _ hx => (Nat.prime_of_mem_primeFactors hx).pos
  have hR_le_prod : R ≤ (∏ p ∈ n.primeFactors, p) *
      (∏ p ∈ (n + 1).primeFactors, p) * (∏ p ∈ (n + 2).primeFactors, p) := by
    calc R
        ≤ ∏ p ∈ (n.primeFactors ∪ (n + 1).primeFactors) ∪ (n + 2).primeFactors, p :=
          prod_le_of_subset_one_le S _ hS_sub hU_one
      _ ≤ (∏ p ∈ n.primeFactors ∪ (n + 1).primeFactors, p) * (∏ p ∈ (n + 2).primeFactors, p) :=
          prod_union_le _ _ h01_one
      _ ≤ ((∏ p ∈ n.primeFactors, p) * (∏ p ∈ (n + 1).primeFactors, p)) *
            (∏ p ∈ (n + 2).primeFactors, p) :=
          Nat.mul_le_mul_right _ (prod_union_le _ _ h0_one)
  have hr0_sq : (∏ p ∈ n.primeFactors, p) ^ 2 ≤ n :=
    rad_sq_le_of_powerful hn hp0
  have hr1_sq : (∏ p ∈ (n + 1).primeFactors, p) ^ 2 ≤ n + 1 :=
    rad_sq_le_of_powerful (by omega) hp1
  have hr2_sq : (∏ p ∈ (n + 2).primeFactors, p) ^ 2 ≤ n + 2 :=
    rad_sq_le_of_powerful (by omega) hp2
  have hR_sq_le : R ^ 2 ≤ (n + 1) ^ 3 := by
    have hmul3 : ((∏ p ∈ n.primeFactors, p) ^ 2) *
        ((∏ p ∈ (n + 1).primeFactors, p) ^ 2) *
        ((∏ p ∈ (n + 2).primeFactors, p) ^ 2) ≤ n * (n + 1) * (n + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hr0_sq hr1_sq) hr2_sq
    have hcub : n * (n + 1) * (n + 2) + (n + 1) = (n + 1) ^ 3 := by ring
    calc R ^ 2
        = R * R := by ring
      _ ≤ ((∏ p ∈ n.primeFactors, p) * (∏ p ∈ (n + 1).primeFactors, p) *
            (∏ p ∈ (n + 2).primeFactors, p)) *
          ((∏ p ∈ n.primeFactors, p) * (∏ p ∈ (n + 1).primeFactors, p) *
            (∏ p ∈ (n + 2).primeFactors, p)) :=
          Nat.mul_le_mul hR_le_prod hR_le_prod
      _ = ((∏ p ∈ n.primeFactors, p) ^ 2) *
          ((∏ p ∈ (n + 1).primeFactors, p) ^ 2) *
          ((∏ p ∈ (n + 2).primeFactors, p) ^ 2) := by ring
      _ ≤ n * (n + 1) * (n + 2) := hmul3
      _ ≤ (n + 1) ^ 3 := by omega
  have hR_one : 1 ≤ R :=
    prod_one_le S (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let X : ℝ := ((n + 1 : ℕ) : ℝ)
  have hX_pos : 0 < X := by
    dsimp [X]
    exact_mod_cast (show 0 < n + 1 by omega)
  have hX_sq_le : X ^ 2 ≤ (K : ℝ) * (R : ℝ) ^ (5 / 4 : ℝ) := by
    have hcast : (((n + 1) ^ 2 : ℕ) : ℝ) = X ^ 2 := by
      dsimp [X]
      push_cast
      ring
    rw [← hcast]
    exact habc_inst
  have hX16_le : (X ^ 2) ^ 8 ≤ ((K : ℝ) * (R : ℝ) ^ (5 / 4 : ℝ)) ^ 8 :=
    pow_le_pow_nonneg (sq_nonneg X) hX_sq_le 8
  have hp2 : ((R : ℝ) ^ (5 / 4 : ℝ)) ^ 2 = (R : ℝ) ^ (5 / 2 : ℝ) := by
    rw [sq, ← Real.rpow_add hR_pos]
    norm_num
  have hp4 : ((R : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (R : ℝ) ^ (5 : ℝ) := by
    rw [sq, ← Real.rpow_add hR_pos]
    norm_num
  have hp8 : ((R : ℝ) ^ (5 : ℝ)) ^ 2 = (R : ℝ) ^ (10 : ℕ) := by
    rw [sq, ← Real.rpow_add hR_pos, show (5 : ℝ) + 5 = ((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hrpow8 : ((R : ℝ) ^ (5 / 4 : ℝ)) ^ 8 = ((R : ℝ) ^ 2) ^ 5 := by
    calc ((R : ℝ) ^ (5 / 4 : ℝ)) ^ 8
        = ((((R : ℝ) ^ (5 / 4 : ℝ)) ^ 2) ^ 2) ^ 2 := by ring
      _ = (R : ℝ) ^ (10 : ℕ) := by rw [hp2, hp4, hp8]
      _ = ((R : ℝ) ^ 2) ^ 5 := by ring
  have hR_sq_real : (R : ℝ) ^ 2 ≤ X ^ 3 := by
    dsimp [X]
    exact_mod_cast hR_sq_le
  have hR10_le : ((R : ℝ) ^ 2) ^ 5 ≤ (X ^ 3) ^ 5 :=
    pow_le_pow_nonneg (sq_nonneg (R : ℝ)) hR_sq_real 5
  have hK8_nn : (0 : ℝ) ≤ (K : ℝ) ^ 8 := pow_nonneg (Nat.cast_nonneg K) 8
  have hchain : X ^ 16 ≤ (K : ℝ) ^ 8 * X ^ 15 := by
    calc X ^ 16
        = (X ^ 2) ^ 8 := by ring
      _ ≤ ((K : ℝ) * (R : ℝ) ^ (5 / 4 : ℝ)) ^ 8 := hX16_le
      _ = (K : ℝ) ^ 8 * ((R : ℝ) ^ (5 / 4 : ℝ)) ^ 8 := by ring
      _ = (K : ℝ) ^ 8 * ((R : ℝ) ^ 2) ^ 5 := by rw [hrpow8]
      _ ≤ (K : ℝ) ^ 8 * (X ^ 3) ^ 5 := mul_le_mul_of_nonneg_left hR10_le hK8_nn
      _ = (K : ℝ) ^ 8 * X ^ 15 := by ring
  have hX15_pos : 0 < X ^ 15 := pow_pos hX_pos 15
  have hX_le_K8 : X ≤ (K : ℝ) ^ 8 := by
    have hsplit_pow : X ^ 16 = X * X ^ 15 := by ring
    rw [hsplit_pow] at hchain
    nlinarith
  dsimp [X] at hX_le_K8
  rw [← Nat.cast_pow] at hX_le_K8
  exact Nat.cast_le.mp hX_le_K8

end Conjectures.Erdos.AlpogeAbcPowerfulTriple364CutoffAux

theorem Conjectures.Erdos.AlpogeAbcPowerfulTriple364Cutoff : ((
  let tower : ℕ → ℕ → ℕ := ( fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h); ∀ n : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → (c : ℝ) ≤ (Nat.cast (tower 3 (12 * n + 90)) : ℝ) * (Nat.cast (∏ p ∈ Nat.primeFactors (a * b * c), p) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))
) → (
  let tower : ℕ → ℕ → ℕ := ( fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h);
  let powerful := fun n : ℕ => ∀ p ∈ n.primeFactors, p^2 ∣ n
  ∀ n : ℕ, 0 < n → powerful n → powerful (n+1) → powerful (n+2) →
    n+1 ≤ (tower 3 126)^8
)) := by
  intro habc _tower _powerful n hn hp0 hp1 hp2
  let tf : ℕ → ℕ → ℕ := fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h
  have h126 : 12 * 3 + 90 = 126 := by decide
  have htf : ∀ t : ℕ, tf t (12 * 3 + 90) = tf t 126 := fun t => congrArg (tf t) h126
  refine Conjectures.Erdos.AlpogeAbcPowerfulTriple364CutoffAux.main_aux (tf 3 126) ?_ n hn hp0 hp1 hp2
  intro a b c ha hb hcop hsum
  have hinst :
      (c : ℝ) ≤ (Nat.cast (tf 3 (12 * 3 + 90)) : ℝ) *
        (Nat.cast (∏ p ∈ Nat.primeFactors (a * b * c), p) : ℝ) ^ (1 + 1 / (((3 : ℕ) : ℝ) + 1)) :=
    habc 3 a b c ha hb hcop hsum
  exact Eq.mp
    (congrArg
      (fun k : ℕ =>
        (c : ℝ) ≤ (Nat.cast k : ℝ) *
          (Nat.cast (∏ p ∈ Nat.primeFactors (a * b * c), p) : ℝ) ^ (1 + 1 / (((3 : ℕ) : ℝ) + 1)))
      (htf 3))
    hinst
