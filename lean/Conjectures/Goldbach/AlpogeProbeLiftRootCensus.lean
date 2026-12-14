import Mathlib
open Finset

private lemma splitDiv {p x y : ℤ} (hp : Prime p) (a b : ℕ)
    (hn : ¬ p^(a+1) ∣ x) (h : p^(a+b) ∣ x*y) : p^b ∣ y := by
  induction a generalizing x with
  | zero =>
    simp only [zero_add, pow_one] at hn h
    exact hp.pow_dvd_of_dvd_mul_left _ hn h
  | succ a ih =>
    by_cases hpx : p ∣ x
    · obtain ⟨z,rfl⟩ := hpx
      rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] at hn
      rw [Nat.succ_add, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      exact ih hn h
    · exact hp.pow_dvd_of_dvd_mul_left _ hpx ((pow_dvd_pow p (by omega : b ≤ a.succ + b)).trans h)

private lemma countCong (d n a : ℕ) (hd : 0 < d) :
    ((range (d*n)).filter fun x : ℕ => (d:ℤ) ∣ (a:ℤ)-x).card = n := by
  let f : ℕ → ℕ := fun i => a % d + d*i
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have he : ((range (d*n)).filter fun x : ℕ => (d:ℤ) ∣ (a:ℤ)-x) = (range n).image f := by
    ext x
    rw [mem_filter, mem_range, ← Nat.modEq_iff_dvd, mem_image]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨x/d, mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm])), ?_⟩
      unfold f
      rw [← show x % d = a % d from hx', Nat.mod_add_div]
    · rintro ⟨i,hi,rfl⟩
      rw [mem_range] at hi
      constructor
      · unfold f
        have ht := Nat.mul_le_mul_left d (show i+1 ≤ n from hi)
        rw [Nat.mul_add, Nat.mul_one] at ht
        have := Nat.mod_lt a hd
        omega
      · unfold Nat.ModEq f
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [he, card_image_of_injective _ hinj, card_range]

theorem Conjectures.Goldbach.AlpogeProbeLiftRootCensus : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → 0 < N →
      let v := N.factorization p
      ((Finset.range (p^k)).filter fun x => (↑p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x)).card = if k ≤ 2*v then p^(k/2) else 2*p^v) := by
  intro N p hp k hk hN
  let v := N.factorization p
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpd : 0 < p := hp.pos
  have hdiv (i : ℕ) : (p:ℤ)^i ∣ N ↔ i ≤ v := by
    rw [← Int.natCast_pow, Int.natCast_dvd_natCast]
    exact hp.pow_dvd_iff_le_factorization hN.ne'
  have hcount (i j : ℕ) (hij : k = i+j) :
      ((range (p^k)).filter fun x : ℕ => (p:ℤ)^i ∣ (x:ℤ)).card = p^j := by
    have h := countCong (p^i) (p^j) 0 (by positivity)
    rw [hij, pow_add]
    simpa using h
  classical
  have hroot : ((Finset.range (p^k)).filter fun x => (↑p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x)).card =
      ((range (p^k)).filter fun x : ℕ => (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x)).card := by
    symm
    apply card_bij (fun (i : ℕ) _ => (i:ℤ))
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      simp [hi.1, hi.2]
    · intro i _ j _ he
      exact Int.ofNat_injective he
    · intro j hj
      simp at hj
      rcases hj with ⟨⟨i, hi, rfl⟩, hj⟩
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hj⟩, rfl⟩
  rw [hroot]
  change _ = if k ≤ 2*v then p^(k/2) else 2*p^v
  split
  next h =>
    let r := k - k/2
    have hr : r ≤ v := by omega
    have hnr := (hdiv r).mpr hr
    rw [← hcount r (k/2) (by omega)]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · intro hxy
      by_contra hx
      have hn : ¬ (p:ℤ)^(r-1+1) ∣ (x:ℤ) := by rwa [show r-1+1 = r by omega]
      have hy := splitDiv hpi (r-1) r hn
        ((pow_dvd_pow (p:ℤ) (by omega : r-1+r ≤ k)).trans hxy)
      exact hx (by simpa using dvd_sub hnr hy)
    · intro hx
      have hy := dvd_sub hnr hx
      have hz := mul_dvd_mul hx hy
      rw [← pow_add] at hz
      exact (pow_dvd_pow (p:ℤ) (by omega : k ≤ r+r)).trans hz
  next h =>
    let r := k - v
    have hr : v+1 ≤ r := by omega
    have hn := (hdiv v).mpr le_rfl
    have nh : ¬ (p:ℤ)^(v+1) ∣ N := fun h' => by have := (hdiv _).mp h'; omega
    let S := range (p^k)
    let A := S.filter fun x : ℕ => (p:ℤ)^r ∣ (x:ℤ)
    let B := S.filter fun x : ℕ => (p:ℤ)^r ∣ (N:ℤ)-x
    have hd : Disjoint A B := by
      apply disjoint_left.mpr
      intro x ha hb
      apply nh
      apply (pow_dvd_pow (p:ℤ) hr).trans
      simpa using dvd_add (mem_filter.mp hb).2 (mem_filter.mp ha).2
    have he : (S.filter fun x : ℕ => (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x)) = A ∪ B := by
      ext x
      simp only [A, B, mem_union, mem_filter, ← and_or_left]
      apply and_congr_right
      intro _
      constructor
      · intro hxy
        by_cases hx : (p:ℤ)^(v+1) ∣ (x:ℤ)
        · left
          apply splitDiv hpi v r (x := (N:ℤ)-x)
          · intro hy
            exact nh (by simpa using dvd_add hy hx)
          · rw [show v+r = k by omega, mul_comm]
            exact hxy
        · right
          exact splitDiv hpi v r hx (by rw [show v+r = k by omega]; exact hxy)
      · rintro (hx|hy)
        · have hv := (pow_dvd_pow (p:ℤ) (by omega : v ≤ r)).trans hx
          rw [show k = r+v by omega, pow_add]
          exact mul_dvd_mul hx (dvd_sub hn hv)
        · have hv := (pow_dvd_pow (p:ℤ) (by omega : v ≤ r)).trans hy
          rw [show k = v+r by omega, pow_add]
          exact mul_dvd_mul (by simpa using dvd_sub hn hv) hy
    have hc : A.card = p^v := hcount r v (by omega)
    have hb : B.card = p^v := by
      unfold B S
      rw [show k = r+v by omega, pow_add, ← Int.natCast_pow]
      exact countCong _ _ N (by positivity)
    change (S.filter fun x : ℕ => (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x)).card = _
    rw [he, card_union_of_disjoint hd, hc, hb, two_mul]
