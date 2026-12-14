import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Defs
namespace Strip443
lemma digit_bound (N n : ℕ) (hn : n < 65536 ^ N) :
    n % 65535 ≤ ∑ j ∈ Finset.range N, dig n j := by
  induction N generalizing n with
  | zero => simp_all
  | succ N ih =>
    have hq : n / 65536 < 65536 ^ N := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa [pow_succ, Nat.mul_comm] using hn
    have hh := ih (n / 65536) hq
    have he : n % 65535 = (n % 65536 + (n / 65536) % 65535) % 65535 := by
      conv_lhs => rw [← Nat.mod_add_div n 65536]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [Finset.sum_range_succ']
    have hd : ∀ j, dig n (j + 1) = dig (n / 65536) j := by
      intro j
      simp [dig, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    simp_rw [hd]
    simp only [dig, pow_zero, Nat.div_one]
    rw [he]
    simpa [Nat.add_comm, dig] using le_trans (Nat.mod_le (n % 65536 + (n / 65536) % 65535) 65535) (Nat.add_le_add_left hh (n % 65536))


theorem avoid_of_bounds (v : Fin 12 → ZMod 443) (s : Fin 12 → ZMod 443)
    (w : ℕ) (hw : w < 65536 ^ 443) (a c : Fin 12 → ℕ)
    (ha : ∀ i, (a i : ZMod 443) * v i = 1)
    (hs : ∑ i, c i < w % 65535)
    (hb : ∀ i, (∑ j ∈ Finset.range 43,
      dig w ((((a i : ZMod 443) * s i).val + a i * j) % 443)) ≤ c i) :
    ∃ x : ZMod 443, ∀ i, 43 ≤ (v i * x - s i).val := by
  classical
  by_contra hn
  have hc : ∀ x : Fin 443, ∃ p : Fin 12 × Fin 43,
      (((a p.1 : ZMod 443) * s p.1).val + a p.1 * p.2.val) % 443 = x.val := by
    intro x
    have hx : ∃ i, (v i * (x.val : ZMod 443) - s i).val < 43 := by
      have hneg : ∀ x : ZMod 443, ∃ i, (v i * x - s i).val < 43 := by simpa only [not_exists, not_forall, not_le] using hn
      exact hneg (x.val : ZMod 443)
    obtain ⟨i, hi⟩ := hx
    refine ⟨(i, ⟨_, hi⟩), ?_⟩
    have he : (a i : ZMod 443) * s i +
        (a i : ZMod 443) * (v i * (x.val : ZMod 443) - s i) = (x.val : ZMod 443) := by
      linear_combination (x.val : ZMod 443) * ha i
    have hv := congrArg ZMod.val he
    simpa [ZMod.val_add, ZMod.val_mul, Nat.add_mod, Nat.mul_mod,
      ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt] using hv
  choose e he using hc
  have hinj : Function.Injective e := by
    intro x y h
    apply Fin.ext
    rw [← he x, ← he y, h]
  have hsum : (∑ x : Fin 443, dig w x.val) ≤
      ∑ p : Fin 12 × Fin 43,
        dig w ((((a p.1 : ZMod 443) * s p.1).val + a p.1 * p.2.val) % 443) := by
    apply Finset.sum_le_sum_of_injOn e (hinj.injOn)
    · intro p hp
      exact Finset.mem_univ _
    · intro x hx
      exact le_of_eq (congrArg (dig w) (he x).symm)
    · intros
      exact Nat.zero_le _
  have ht : (∑ p : Fin 12 × Fin 43,
        dig w ((((a p.1 : ZMod 443) * s p.1).val + a p.1 * p.2.val) % 443)) ≤ ∑ i, c i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i hi
    rw [Fin.sum_univ_eq_sum_range (fun j => dig w ((((a i : ZMod 443) * s i).val + a i * j) % 443))]
    exact hb i
  have hd := digit_bound 443 w hw
  rw [← Fin.sum_univ_eq_sum_range] at hd
  omega
end Strip443
