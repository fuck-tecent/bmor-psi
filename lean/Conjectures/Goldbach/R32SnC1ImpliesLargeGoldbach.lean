import Mathlib

theorem Conjectures.Goldbach.R32SnC1ImpliesLargeGoldbach : (by
    classical
    have pn : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    have Sn : ℕ → AddSubmonoid ℕ := fun n =>
      AddSubmonoid.closure {q : ℕ | q.Prime ∧ pn n ≤ q}
    have f : ℕ → ℕ := fun n => sSup {m : ℕ | m ∉ (Sn n : Set ℕ)}
    have atom : ℕ → ℕ → Prop := fun n m => m ∈ (Sn n : Set ℕ) ∧ m ≠ 0 ∧
      ¬ ∃ a b : ℕ, a ∈ (Sn n : Set ℕ) ∧ b ∈ (Sn n : Set ℕ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = m
    have u : ℕ → ℕ := fun n => sSup {m : ℕ | atom n m}
    have genus : ℕ → ℕ := fun n =>
      ((Finset.range (f n + 1)).filter (fun m : ℕ => m ∉ (Sn n : Set ℕ))).card
    have emb : ℕ → ℕ := fun n =>
      ((Finset.range (f n + pn n + 1)).filter (fun m : ℕ => atom n m)).card
    exact ∀ c : ℕ, c < 4 →
      (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → f (n + 1) ≤ c * pn n) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  classical
  let z (n : ℕ) := Nat.nth Nat.Prime (n-1)
  let gen (n : ℕ) : Set ℕ := {q : ℕ | q.Prime ∧ z n ≤ q}
  let S (n : ℕ) := AddSubmonoid.closure (gen n)
  let F (n : ℕ) := sSup {m : ℕ | m ∉ S n}
  have partition (N : ℕ) (h8 : 8 ≤ N) :
      ∃ n : ℕ, 1 ≤ n ∧ 4*z n ≤ N ∧ N < 4*z (n+1) := by
    have big : ∃ j : ℕ, N < 4*z (j+1) := by
      refine ⟨N+1, ?_⟩
      have hh : (N+1)+2 ≤ z ((N+1)+1) := by
        simpa only [z, Nat.add_sub_cancel] using Nat.add_two_le_nth_prime (N+1)
      omega
    let n := Nat.find big
    have high : N < 4*z (n+1) := Nat.find_spec big
    have hn : 1 ≤ n := by
      by_contra! h
      have eq : n = 0 := by omega
      have first : z 1 = 2 := Nat.nth_prime_zero_eq_two
      rw [eq] at high
      change N < 4*z 1 at high
      omega
    have prior := Nat.find_min big (show n-1 < Nat.find big by change n-1 < n; omega)
    change ¬ N < 4*z (n-1+1) at prior
    rw [show n-1+1 = n by omega] at prior
    exact ⟨n, hn, le_of_not_gt prior, high⟩
  have rep (n N : ℕ) (hn : 1 ≤ n) (hpos : 0 < N) (he : Even N)
      (hF : F (n+1) < N) (hU : N < 4*z (n+1)) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = N := by
    have hp : (z (n+1)).Prime := Nat.prime_nth_prime _
    have htwo : 2 < z (n+1) := by
      have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
        (show 0 < (n+1)-1 by omega)
      simpa only [z, Nat.nth_prime_zero_eq_two] using h
    obtain ⟨q, hqsize, hq⟩ := Nat.exists_infinite_primes (z (n+1)+1)
    have hpq : z (n+1) < q := by omega
    have coin := frobeniusNumber_pair ((Nat.coprime_primes hp hq).2 hpq.ne) hp.one_lt hq.one_lt
    have sub : ({z (n+1), q} : Set ℕ) ⊆ gen (n+1) := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with h | h
      · subst x
        exact ⟨hp, le_rfl⟩
      · have h' : x = q := Set.mem_singleton_iff.mp h
        subst x
        exact ⟨hq, hpq.le⟩
    have inc := AddSubmonoid.closure_mono sub
    have hb : BddAbove {m : ℕ | m ∉ S (n+1)} := by
      refine ⟨z (n+1)*q-z (n+1)-q, ?_⟩
      intro m hm
      exact coin.2 (show m ∉ AddSubmonoid.closure {z (n+1), q} from fun h => hm (inc h))
    have hm : N ∈ S (n+1) := by
      by_contra h
      have hle : N ≤ F (n+1) := le_csSup hb h
      omega
    obtain ⟨l, hall, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure
      (s := gen (n+1)) hm
    have oddgen {x : ℕ} (hx : x ∈ gen (n+1)) : Odd x := by
      have hx' : x.Prime ∧ z (n+1) ≤ x := hx
      have hxmin := hx'.2
      exact hx'.1.eq_two_or_odd'.resolve_left (by omega)
    obtain ⟨t, ht⟩ := he
    rcases l with _ | ⟨a, l⟩
    · simp only [List.sum_nil] at hsum
      omega
    have ha : a.Prime ∧ z (n+1) ≤ a := hall a (by simp)
    rcases l with _ | ⟨b, l⟩
    · obtain ⟨i, hi⟩ := oddgen (x := a) ha
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      omega
    have hbg : b.Prime ∧ z (n+1) ≤ b := hall b (by simp)
    rcases l with _ | ⟨c, l⟩
    · exact ⟨a, b, ha.1, hbg.1, by simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using hsum⟩
    have hc : c.Prime ∧ z (n+1) ≤ c := hall c (by simp)
    rcases l with _ | ⟨d, tail⟩
    · obtain ⟨i, hi⟩ := oddgen (x := a) ha
      obtain ⟨j, hj⟩ := oddgen (x := b) hbg
      obtain ⟨k, hk⟩ := oddgen (x := c) hc
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      omega
    have hd : d.Prime ∧ z (n+1) ≤ d := hall d (by simp)
    have haMin := ha.2
    have hbMin := hbg.2
    have hcMin := hc.2
    have hdMin := hd.2
    simp only [List.sum_cons] at hsum
    omega
  change ∀ c : ℕ, c < 4 →
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → F (n+1) ≤ c*z n) →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = N
  rintro c hc ⟨n₀, H⟩
  refine ⟨max 8 (4*z (n₀+1)), ?_⟩
  intro N hN he
  have h8 : 8 ≤ N := (le_max_left _ _).trans hN
  have hbase : 4*z (n₀+1) ≤ N := (le_max_right _ _).trans hN
  obtain ⟨n, hn, hlo, hhi⟩ := partition N h8
  have hn₀ : n₀ ≤ n := by
    by_contra! h
    have hz : z (n+1) ≤ z (n₀+1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (by omega : (n+1)-1 ≤ (n₀+1)-1)
    omega
  have hz : 0 < z n := (Nat.prime_nth_prime _).pos
  have strict : c*z n < 4*z n := Nat.mul_lt_mul_of_pos_right hc hz
  exact rep n N hn (by omega) he (((H n hn₀).trans_lt strict).trans_le hlo) hhi
