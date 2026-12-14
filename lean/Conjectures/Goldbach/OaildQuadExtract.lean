import Mathlib

theorem Conjectures.Goldbach.OaildQuadExtract : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => ((Finset.Ioc N (2*N)).filter (fun n => Even n)).filter (fun n => rough (n^2+1))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n^2+1)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n^2+1) = 3)
    ∀ N : ℕ, (H N).card = ((F N).filter (fun n => Nat.Prime (n^2+1))).card + (T N).card) := by
  classical
  intro rough Ω F H T N
  have bound (m : ℕ) (hm : rough m) : Ω m < 4 := by
    have hp := Nat.minFac_prime (show m ≠ 1 from ne_of_gt hm.1)
    have aux (l : List ℕ) (h : ∀ p ∈ l, m.minFac ≤ p) :
        m.minFac ^ l.length ≤ l.prod := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (h a (by simp)) (ih fun p h' => h p (by simp [h']))
    have h := aux m.primeFactorsList fun p h =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
        (Nat.dvd_of_mem_primeFactorsList h)
    rw [Nat.prod_primeFactorsList (by have := hm.1; omega)] at h
    by_contra! he
    exact (hm.2 _ hp (Nat.minFac_dvd m)).not_ge
      ((Nat.pow_le_pow_right hp.pos he).trans h)
  have one (m : ℕ) (hm : 1 < m) (h : Ω m = 1) : m.Prime := by
    obtain ⟨p, e⟩ := List.length_eq_one_iff.mp h
    have hp := Nat.prime_of_mem_primeFactorsList (n := m) (p := p) (by simp [e])
    have eq := Nat.prod_primeFactorsList (n := m) (by omega)
    simp [e] at eq
    exact eq ▸ hp
  have part := Finset.card_filter_add_card_filter_not (s := H N)
    (fun n => Nat.Prime (n^2+1))
  have a : (H N).filter (fun n => Nat.Prime (n^2+1)) =
      (F N).filter (fun n => Nat.Prime (n^2+1)) := by
    ext n
    simp only [H, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, by simp [Ω, Nat.primeFactorsList_prime h.2]⟩, h.2⟩⟩
  have b : (H N).filter (fun n => ¬ Nat.Prime (n^2+1)) = T N := by
    apply Finset.filter_congr
    intro n hn
    obtain ⟨hf, k, hk⟩ := Finset.mem_filter.mp hn
    have hr := (Finset.mem_filter.mp hf).2
    have hb := bound _ hr
    constructor
    · intro h
      have hne : Ω (n^2+1) ≠ 1 := fun e => h (one _ hr.1 e)
      omega
    · intro h hp
      simp [Ω, Nat.primeFactorsList_prime hp] at h
  rw [a, b] at part
  exact part.symm
