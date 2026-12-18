import Conjectures.OddPerfect.ZelinskyZ08.Base

namespace Zed08

def mProd (qs : List ℕ) := (qs.map fun p => p - 1).prod

theorem mProd_cons (x : ℕ) (qs : List ℕ) :
    mProd (x :: qs) = (x - 1) * mProd qs := by simp [mProd]

theorem asTree {n : ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    ∃ l : List ℕ, l.Pairwise (· < ·) ∧ (∀ p ∈ l, p.Prime ∧ Odd p) ∧
      l.length = n.primeFactors.card ∧ l.prod = n ∧ mProd l = n.totient ∧
      l.head? = some n.minFac := by
  have hn0 : n ≠ 0 := by omega
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hs
  have hset : n.primeFactorsList.toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, Nat.mem_primeFactorsList hn0, Nat.mem_primeFactors]
    simp [hn0]
  refine ⟨n.primeFactorsList, ?_, ?_, ?_, Nat.prod_primeFactorsList hn0, ?_, ?_⟩
  · exact ((Nat.primeFactorsList_sorted n).pairwise.and hnd).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  · intro p hp
    obtain ⟨hpr, t, rfl⟩ := (Nat.mem_primeFactorsList hn0).mp hp
    exact ⟨hpr, Nat.not_even_iff_odd.mp
      (fun h => Nat.not_even_iff_odd.mpr ho (h.mul_right t))⟩
  · rw [← hset, List.toFinset_card_of_nodup hnd]
  · rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (by omega), one_mul, ← hset, List.prod_toFinset _ hnd]
    rfl
  · obtain ⟨m, e⟩ : ∃ m : ℕ, n = m + 2 := ⟨n-2, by omega⟩
    rw [e, Nat.primeFactorsList_add_two]
    rfl

theorem unionNextBound {x : ℕ} {qs : List ℕ} (hx : ∀ p ∈ qs, x ≤ p) (hx0 : 0 < x) :
    x * qs.prod ≤ x * mProd qs + qs.length * qs.prod := by
  induction qs with
  | nil => simp [mProd]
  | cons p qs ih =>
    have hp : x ≤ p := hx p (by simp)
    have h := ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, List.length_cons, mProd_cons]
    calc
      x * (p * qs.prod)
          = (p - 1) * (x * qs.prod) + x * qs.prod := by
            rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
            ring
      _ ≤ (p - 1) * (x * mProd qs + qs.length * qs.prod) + p * qs.prod :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hp)
      _ = x * ((p - 1) * mProd qs) +
            qs.length * ((p - 1) * qs.prod) + p * qs.prod := by ring
      _ ≤ x * ((p - 1) * mProd qs) +
            qs.length * (p * qs.prod) + p * qs.prod := by gcongr; omega
      _ = _ := by ring

theorem upperNext {P T x : ℕ} {qs : List ℕ} (hPT : P < T) (hx : ∀ p ∈ qs, x ≤ p)
    (hx0 : 0 < x) (h : T * mProd qs < P * qs.prod) :
    (T - P) * x < qs.length * T := by
  have hmul : (T*x)*qs.prod < (P*x+qs.length*T)*qs.prod := by
    calc
      _ = T * (x * qs.prod) := by ring
      _ ≤ T * (x * mProd qs + qs.length * qs.prod) :=
        Nat.mul_le_mul_left _ (unionNextBound hx hx0)
      _ = x * (T * mProd qs) + (qs.length*T)*qs.prod := by ring
      _ < x * (P * qs.prod) + (qs.length*T)*qs.prod := by gcongr
      _ = _ := by ring
  have hh := Nat.lt_of_mul_lt_mul_right hmul
  rw [Nat.sub_mul]
  have hpx := Nat.mul_le_mul_right x hPT.le
  omega

theorem preserveGap {δ P T : ℕ} {qs : List ℕ} (h : T + δ ≤ P)
    (hqs : ∀ p ∈ qs, 1 ≤ p) : T * mProd qs + δ ≤ P * qs.prod := by
  induction qs generalizing P T with
  | nil => simpa [mProd] using h
  | cons p qs ih =>
    have hp := hqs p (by simp)
    rw [mProd_cons, List.prod_cons, ← Nat.mul_assoc, ← Nat.mul_assoc]
    apply ih _ (fun q hq => hqs q (List.mem_cons_of_mem _ hq))
    calc
      T * (p - 1) + δ ≤ T * p + δ * p :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by simpa using Nat.mul_le_mul_left δ hp)
      _ = (T+δ) * p := by ring
      _ ≤ P * p := Nat.mul_le_mul_right _ h

theorem lowerNext {P T x : ℕ} {qs : List ℕ} (hp : Odd P) (ht : Even T)
    (ht0 : 2 ≤ T) (hxo : Odd x) (hx : 3 ≤ x) (hs : ∀ p ∈ qs, x < p)
    (hne : qs ≠ []) (hd : P * (x::qs).prod < T * mProd (x::qs) + (x+6)) :
    T < (T - P) * x := by
  cases qs with
  | nil => contradiction
  | cons y qs =>
    have hy := hs y (by simp)
    rw [List.prod_cons, List.prod_cons, mProd_cons, mProd_cons,
        ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at hd
    have hgt : P * x < T * (x-1) := by
      by_contra! h
      have hne' : P * x ≠ T * (x-1) := by
        intro he
        exact Nat.not_even_iff_odd.mpr (hp.mul hxo) (he.symm ▸ ht.mul_right (x-1))
      have h1 : T * (x-1) + 1 ≤ P*x := by omega
      refine (not_le.mpr hd) (preserveGap ?_ (fun q hq => ?_))
      · by_cases hbig : 5 ≤ T * (x-1)
        · have h2 := Nat.mul_le_mul_right y h1
          rw [Nat.mul_sub_one]
          rw [Nat.add_mul, one_mul] at h2
          have h3 := Nat.mul_le_mul_left (T*(x-1)) (show 1 ≤ y by omega)
          rw [Nat.mul_one] at h3
          omega
        · have hTsmall := Nat.mul_le_mul_left T (show 2 ≤ x-1 by omega)
          have hxsmall := Nat.mul_le_mul_right (x-1) ht0
          have hT : T = 2 := by omega
          have hx3 : x = 3 := by omega
          subst x T
          have hP : 2 ≤ P := by omega
          have h2 := Nat.mul_le_mul_right y (show 6 ≤ P * 3 by omega)
          omega
      · have := hs q (List.mem_cons_of_mem _ hq)
        omega
    rw [Nat.mul_sub_one] at hgt
    rw [Nat.sub_mul]
    omega

end Zed08
