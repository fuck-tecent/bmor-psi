import Mathlib

private def rogersBase (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m : ℕ => ¬ 4 ∣ m ∧ ¬ 9 ∣ m)).card

private def rogersQ (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m : ℕ => Squarefree m)).card

private theorem rogers_step (n : ℕ) :
    rogersBase (n + 1) = rogersBase n + if ¬ 4 ∣ n + 1 ∧ ¬ 9 ∣ n + 1 then 1 else 0 := by
  have hI : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnew : n + 1 ∉ (Finset.Icc 1 n).filter (fun m : ℕ => ¬ 4 ∣ m ∧ ¬ 9 ∣ m) := by
    simp
  by_cases h : ¬ 4 ∣ n + 1 ∧ ¬ 9 ∣ n + 1 <;>
    simp [rogersBase, hI, Finset.filter_insert, h, hnew]

private theorem rogers_period (n : ℕ) : rogersBase (n + 36) = rogersBase n + 24 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hmod : (¬ 4 ∣ n + 36 + 1 ∧ ¬ 9 ∣ n + 36 + 1) ↔
        (¬ 4 ∣ n + 1 ∧ ¬ 9 ∣ n + 1) := by omega
    rw [show n + 1 + 36 = n + 36 + 1 by omega, rogers_step (n + 36), ih,
      rogers_step n]
    simp only [hmod]
    omega

private theorem rogers_base_bounds (n : ℕ) :
    2 * n ≤ 3 * rogersBase n + 2 ∧ 3 * rogersBase n ≤ 2 * n + 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 36
    · have small : ∀ t : Fin 36,
          2 * t.val ≤ 3 * rogersBase t.val + 2 ∧ 3 * rogersBase t.val ≤ 2 * t.val + 4 := by
        decide
      exact small ⟨n, hn⟩
    · have prev := ih (n - 36) (by omega)
      have next := rogers_period (n - 36)
      rw [show n - 36 + 36 = n by omega] at next
      omega

private theorem rogers_sieve_at (n first last : ℕ) :
    rogersBase n ≤ rogersQ n +
      (∑ p ∈ (Finset.Icc 5 first).filter Nat.Prime, rogersBase (n / p^2)) +
      (∑ p ∈ (Finset.Icc (first+1) last).filter Nat.Prime, n / p^2) +
      ∑ d ∈ Finset.Icc (last+1) n, n / d^2 := by
  classical
  let base (b : ℕ) := (Finset.Icc 1 b).filter (fun k : ℕ => ¬4 ∣ k ∧ ¬9 ∣ k)
  let good := (Finset.Icc 1 n).filter (fun k : ℕ => Squarefree k)
  let small := (Finset.Icc 5 first).filter Nat.Prime
  let middle := (Finset.Icc (first+1) last).filter Nat.Prime
  let large := Finset.Icc (last+1) n
  let multiples (p : ℕ) (s : Finset ℕ) := s.image (fun k => p^2 * k)
  let low := small.biUnion (fun p => multiples p (base (n / p^2)))
  let rest (s : Finset ℕ) := s.biUnion (fun p => multiples p (Finset.Icc 1 (n / p^2)))
  have cover : base n ⊆ ((good ∪ low) ∪ rest middle) ∪ rest large := by
    intro m hm
    have hm' : m ∈ Finset.Icc 1 n ∧ (¬4 ∣ m ∧ ¬9 ∣ m) := Finset.mem_filter.mp hm
    obtain ⟨hmI, h4, h9⟩ := hm'
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hmI
    simp only [Finset.mem_union]
    by_cases hsq : Squarefree m
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hmI, hsq⟩)))
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hd⟩ := hsq
    have hd2 : p ^ 2 ∣ m := by simpa [pow_two] using hd
    have hp5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact h4 (by simpa using hd2)
      have h3 : p ≠ 3 := by rintro rfl; exact h9 (by simpa using hd2)
      have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have hpn : p ≤ n := (Nat.le_of_dvd hm1 ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd2)).trans hmn
    obtain ⟨k, hk⟩ := hd2
    have hkp : 1 ≤ k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      omega
    have hkI : k ∈ Finset.Icc 1 (n / p^2) := Finset.mem_Icc.mpr
      ⟨hkp, (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr (by simpa [Nat.mul_comm, hk] using hmn)⟩
    have hmul : ∀ s : Finset ℕ, k ∈ s → m ∈ multiples p s :=
      fun s hs => Finset.mem_image.mpr ⟨k, hs, hk.symm⟩
    by_cases hfirst : p ≤ first
    · apply Or.inl ∘ Or.inl ∘ Or.inr
      have hsmall : p ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hfirst⟩, hp⟩
      have hkbase : k ∈ base (n / p^2) := by
        refine Finset.mem_filter.mpr ⟨hkI, fun h => h4 ?_, fun h => h9 ?_⟩ <;>
          simpa only [hk] using dvd_mul_of_dvd_right h (p^2)
      exact Finset.mem_biUnion.mpr ⟨p, hsmall, hmul _ hkbase⟩
    by_cases hlast : p ≤ last
    · apply Or.inl ∘ Or.inr
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hlast⟩, hp⟩, hmul _ hkI⟩
    · exact Or.inr (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_Icc.mpr ⟨by omega, hpn⟩, hmul _ hkI⟩)
  have hlow : low.card ≤ ∑ p ∈ small, rogersBase (n / p^2) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hrest (s : Finset ℕ) : (rest s).card ≤ ∑ p ∈ s, n / p^2 := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro p _
    calc
      (multiples p (Finset.Icc 1 (n / p^2))).card ≤ (Finset.Icc 1 (n / p^2)).card :=
        Finset.card_image_le
      _ = n / p^2 := by simp
  change (base n).card ≤ good.card + (∑ p ∈ small, rogersBase (n / p^2)) +
    (∑ p ∈ middle, n / p^2) + ∑ p ∈ large, n / p^2
  have hcard := Finset.card_le_card cover
  have h1 := Finset.card_union_le good low
  have h2 := Finset.card_union_le (good ∪ low) (rest middle)
  have h3 := Finset.card_union_le ((good ∪ low) ∪ rest middle) (rest large)
  have hmiddle := hrest middle
  have hlarge := hrest large
  omega

private theorem rogers_sieve (n : ℕ) :
    rogersBase n ≤ rogersQ n +
      (∑ p ∈ (Finset.Icc 5 43).filter Nat.Prime, rogersBase (n / p^2)) +
      (∑ p ∈ (Finset.Icc 44 1200).filter Nat.Prime, n / p^2) +
      ∑ d ∈ Finset.Icc 1201 n, n / d^2 :=
  rogers_sieve_at n 43 1200

private def rogersReciprocalWeight (p : ℕ) : ℕ := 99999999 / p ^ 2 + 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem rogers_small_prime_sum :
    ((Finset.Icc 5 43).filter Nat.Prime).card = 12 ∧
    (∑ p ∈ (Finset.Icc 5 43).filter Nat.Prime, rogersReciprocalWeight p) = 8680632 := by
  decide +kernel

private abbrev rogersWheelOK (p : ℕ) : Prop :=
  p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧
    p % 17 ≠ 0 ∧ p % 19 ≠ 0 ∧ p % 23 ≠ 0 ∧ p % 29 ≠ 0 ∧ p % 31 ≠ 0

private def rogersWheelWeight (p : ℕ) : ℕ :=
  if rogersWheelOK p then rogersReciprocalWeight p else 0

private theorem rogers_wheel_prime {p : ℕ} (hp : p.Prime) (h44 : 44 ≤ p) :
    rogersWheelWeight p = rogersReciprocalWeight p := by
  have hmod (d : ℕ) (hd : 2 ≤ d) (hdp : d < p) : p % d ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have hw : rogersWheelOK p := by
    unfold rogersWheelOK
    repeat' apply And.intro
    all_goals apply hmod <;> omega
  simp [rogersWheelWeight, hw]

private def rogersWheelBlock (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rogersWheelBlock a k + rogersWheelWeight (a + k)

private theorem rogers_wheel_block_eq (a l : ℕ) :
    (∑ p ∈ Finset.Ico a (a + l), rogersWheelWeight p) = rogersWheelBlock a l := by
  induction l with
  | zero => simp [rogersWheelBlock]
  | succ l ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a l), ih]
    rfl

private theorem rogers_wheel_extend {a b l r s : ℕ} (hab : a ≤ b)
    (hle : (∑ p ∈ Finset.Ico a b, rogersWheelWeight p) = r) (hri : rogersWheelBlock b l = s) :
    (∑ p ∈ Finset.Ico a (b + l), rogersWheelWeight p) = r + s := by
  rw [← Finset.sum_Ico_consecutive _ hab (Nat.le_add_right b l), hle, rogers_wheel_block_eq, hri]

private theorem rogers_wheel_sum :
    (∑ p ∈ Finset.Ico 44 1201, rogersWheelWeight p) = 422757 := by
  have h0 : (∑ p ∈ Finset.Ico 44 44, rogersWheelWeight p) = 0 := by simp
  have h1 : (∑ p ∈ Finset.Ico 44 76, rogersWheelWeight p) = 197354 :=
    rogers_wheel_extend (b := 44) (l := 32) (s := 197354) (by decide) h0 (by decide +kernel)
  have h2 : (∑ p ∈ Finset.Ico 44 108, rogersWheelWeight p) = 279112 :=
    rogers_wheel_extend (b := 76) (l := 32) (s := 81758) (by decide) h1 (by decide +kernel)
  have h3 : (∑ p ∈ Finset.Ico 44 140, rogersWheelWeight p) = 317894 :=
    rogers_wheel_extend (b := 108) (l := 32) (s := 38782) (by decide) h2 (by decide +kernel)
  have h4 : (∑ p ∈ Finset.Ico 44 172, rogersWheelWeight p) = 338192 :=
    rogers_wheel_extend (b := 140) (l := 32) (s := 20298) (by decide) h3 (by decide +kernel)
  have h5 : (∑ p ∈ Finset.Ico 44 204, rogersWheelWeight p) = 358239 :=
    rogers_wheel_extend (b := 172) (l := 32) (s := 20047) (by decide) h4 (by decide +kernel)
  have h6 : (∑ p ∈ Finset.Ico 44 236, rogersWheelWeight p) = 368187 :=
    rogers_wheel_extend (b := 204) (l := 32) (s := 9948) (by decide) h5 (by decide +kernel)
  have h7 : (∑ p ∈ Finset.Ico 44 268, rogersWheelWeight p) = 376209 :=
    rogers_wheel_extend (b := 236) (l := 32) (s := 8022) (by decide) h6 (by decide +kernel)
  have h8 : (∑ p ∈ Finset.Ico 44 300, rogersWheelWeight p) = 383938 :=
    rogers_wheel_extend (b := 268) (l := 32) (s := 7729) (by decide) h7 (by decide +kernel)
  have h9 : (∑ p ∈ Finset.Ico 44 332, rogersWheelWeight p) = 388964 :=
    rogers_wheel_extend (b := 300) (l := 32) (s := 5026) (by decide) h8 (by decide +kernel)
  have h10 : (∑ p ∈ Finset.Ico 44 364, rogersWheelWeight p) = 393077 :=
    rogers_wheel_extend (b := 332) (l := 32) (s := 4113) (by decide) h9 (by decide +kernel)
  have h11 : (∑ p ∈ Finset.Ico 44 396, rogersWheelWeight p) = 396579 :=
    rogers_wheel_extend (b := 364) (l := 32) (s := 3502) (by decide) h10 (by decide +kernel)
  have h12 : (∑ p ∈ Finset.Ico 44 428, rogersWheelWeight p) = 399569 :=
    rogers_wheel_extend (b := 396) (l := 32) (s := 2990) (by decide) h11 (by decide +kernel)
  have h13 : (∑ p ∈ Finset.Ico 44 460, rogersWheelWeight p) = 402647 :=
    rogers_wheel_extend (b := 428) (l := 32) (s := 3078) (by decide) h12 (by decide +kernel)
  have h14 : (∑ p ∈ Finset.Ico 44 492, rogersWheelWeight p) = 405317 :=
    rogers_wheel_extend (b := 460) (l := 32) (s := 2670) (by decide) h13 (by decide +kernel)
  have h15 : (∑ p ∈ Finset.Ico 44 524, rogersWheelWeight p) = 407236 :=
    rogers_wheel_extend (b := 492) (l := 32) (s := 1919) (by decide) h14 (by decide +kernel)
  have h16 : (∑ p ∈ Finset.Ico 44 556, rogersWheelWeight p) = 407913 :=
    rogers_wheel_extend (b := 524) (l := 32) (s := 677) (by decide) h15 (by decide +kernel)
  have h17 : (∑ p ∈ Finset.Ico 44 588, rogersWheelWeight p) = 409760 :=
    rogers_wheel_extend (b := 556) (l := 32) (s := 1847) (by decide) h16 (by decide +kernel)
  have h18 : (∑ p ∈ Finset.Ico 44 620, rogersWheelWeight p) = 411664 :=
    rogers_wheel_extend (b := 588) (l := 32) (s := 1904) (by decide) h17 (by decide +kernel)
  have h19 : (∑ p ∈ Finset.Ico 44 652, rogersWheelWeight p) = 412641 :=
    rogers_wheel_extend (b := 620) (l := 32) (s := 977) (by decide) h18 (by decide +kernel)
  have h20 : (∑ p ∈ Finset.Ico 44 684, rogersWheelWeight p) = 413991 :=
    rogers_wheel_extend (b := 652) (l := 32) (s := 1350) (by decide) h19 (by decide +kernel)
  have h21 : (∑ p ∈ Finset.Ico 44 716, rogersWheelWeight p) = 414604 :=
    rogers_wheel_extend (b := 684) (l := 32) (s := 613) (by decide) h20 (by decide +kernel)
  have h22 : (∑ p ∈ Finset.Ico 44 748, rogersWheelWeight p) = 415541 :=
    rogers_wheel_extend (b := 716) (l := 32) (s := 937) (by decide) h21 (by decide +kernel)
  have h23 : (∑ p ∈ Finset.Ico 44 780, rogersWheelWeight p) = 416405 :=
    rogers_wheel_extend (b := 748) (l := 32) (s := 864) (by decide) h22 (by decide +kernel)
  have h24 : (∑ p ∈ Finset.Ico 44 812, rogersWheelWeight p) = 417031 :=
    rogers_wheel_extend (b := 780) (l := 32) (s := 626) (by decide) h23 (by decide +kernel)
  have h25 : (∑ p ∈ Finset.Ico 44 844, rogersWheelWeight p) = 417764 :=
    rogers_wheel_extend (b := 812) (l := 32) (s := 733) (by decide) h24 (by decide +kernel)
  have h26 : (∑ p ∈ Finset.Ico 44 876, rogersWheelWeight p) = 418310 :=
    rogers_wheel_extend (b := 844) (l := 32) (s := 546) (by decide) h25 (by decide +kernel)
  have h27 : (∑ p ∈ Finset.Ico 44 908, rogersWheelWeight p) = 418949 :=
    rogers_wheel_extend (b := 876) (l := 32) (s := 639) (by decide) h26 (by decide +kernel)
  have h28 : (∑ p ∈ Finset.Ico 44 940, rogersWheelWeight p) = 419419 :=
    rogers_wheel_extend (b := 908) (l := 32) (s := 470) (by decide) h27 (by decide +kernel)
  have h29 : (∑ p ∈ Finset.Ico 44 972, rogersWheelWeight p) = 419969 :=
    rogers_wheel_extend (b := 940) (l := 32) (s := 550) (by decide) h28 (by decide +kernel)
  have h30 : (∑ p ∈ Finset.Ico 44 1004, rogersWheelWeight p) = 420381 :=
    rogers_wheel_extend (b := 972) (l := 32) (s := 412) (by decide) h29 (by decide +kernel)
  have h31 : (∑ p ∈ Finset.Ico 44 1036, rogersWheelWeight p) = 420960 :=
    rogers_wheel_extend (b := 1004) (l := 32) (s := 579) (by decide) h30 (by decide +kernel)
  have h32 : (∑ p ∈ Finset.Ico 44 1068, rogersWheelWeight p) = 421413 :=
    rogers_wheel_extend (b := 1036) (l := 32) (s := 453) (by decide) h31 (by decide +kernel)
  have h33 : (∑ p ∈ Finset.Ico 44 1100, rogersWheelWeight p) = 421839 :=
    rogers_wheel_extend (b := 1068) (l := 32) (s := 426) (by decide) h32 (by decide +kernel)
  have h34 : (∑ p ∈ Finset.Ico 44 1132, rogersWheelWeight p) = 422244 :=
    rogers_wheel_extend (b := 1100) (l := 32) (s := 405) (by decide) h33 (by decide +kernel)
  have h35 : (∑ p ∈ Finset.Ico 44 1164, rogersWheelWeight p) = 422470 :=
    rogers_wheel_extend (b := 1132) (l := 32) (s := 226) (by decide) h34 (by decide +kernel)
  have h36 : (∑ p ∈ Finset.Ico 44 1196, rogersWheelWeight p) = 422757 :=
    rogers_wheel_extend (b := 1164) (l := 32) (s := 287) (by decide) h35 (by decide +kernel)
  have h37 : (∑ p ∈ Finset.Ico 44 1201, rogersWheelWeight p) = 422757 :=
    rogers_wheel_extend (b := 1196) (l := 5) (s := 0) (by decide) h36 (by decide +kernel)
  exact h37

private theorem rogers_middle_prime_sum :
    (∑ p ∈ (Finset.Icc 44 1200).filter Nat.Prime, rogersReciprocalWeight p) ≤ 422757 := by
  calc
    _ ≤ ∑ p ∈ Finset.Icc 44 1200, rogersWheelWeight p := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : p.Prime
      · rw [if_pos h, rogers_wheel_prime h (Finset.mem_Icc.mp hp).1]
      · rw [if_neg h]
        exact Nat.zero_le _
    _ = _ := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      exact rogers_wheel_sum

private theorem rogers_scaled_div (n p : ℕ) (hp : 0 < p) :
    100000000 * (n / p ^ 2) ≤ n * rogersReciprocalWeight p := by
  have h : 100000000 ≤ p ^ 2 * rogersReciprocalWeight p :=
    Nat.lt_mul_div_succ 99999999 (pow_pos hp 2)
  calc
    _ ≤ (p ^ 2 * rogersReciprocalWeight p) * (n / p ^ 2) := Nat.mul_le_mul_right _ h
    _ = (n / p ^ 2 * p ^ 2) * rogersReciprocalWeight p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n (p ^ 2))

private theorem rogers_tail_step (n m : ℕ) (hm : 0 < m) :
    n / (m + 1) ^ 2 + n / (m + 1) ≤ n / m := by
  have hk : n / (m + 1) ^ 2 * (m + 1) ≤ n / (m + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr
    calc
      n / (m + 1) ^ 2 * (m + 1) * (m + 1) = n / (m + 1) ^ 2 * ((m + 1) ^ 2) := by ring
      _ ≤ n := Nat.div_mul_le_self _ _
  have hkm := (Nat.mul_le_mul_left (n / (m + 1) ^ 2) (Nat.le_succ m)).trans hk
  apply (Nat.le_div_iff_mul_le hm).mpr
  calc
    _ ≤ n / (m + 1) * m + n / (m + 1) := by rw [Nat.add_mul]; omega
    _ = n / (m + 1) * (m + 1) := (Nat.mul_succ _ _).symm
    _ ≤ n := Nat.div_mul_le_self _ _

private theorem rogers_tail_bound (n m : ℕ) (hm : 1200 ≤ m) :
    (∑ d ∈ Finset.Icc 1201 m, n / d ^ 2) + n / m ≤ n / 1200 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1201 ≤ m + 1)]
    have hs := rogers_tail_step n m (by omega)
    omega

private theorem rogers_large (n : ℕ) (hn : 12000 ≤ n)
    (hl : ∀ x, 2*x ≤ 3*rogersBase x+2) (hu : ∀ x, 3*rogersBase x ≤ 2*x+4)
    (hs : rogersBase n ≤ rogersQ n +
      (∑ p ∈ (Finset.Icc 5 43).filter Nat.Prime, rogersBase (n/p^2)) +
      (∑ p ∈ (Finset.Icc 44 1200).filter Nat.Prime, n/p^2) +
      ∑ d ∈ Finset.Icc 1201 n, n/d^2) :
    53*n ≤ 88*rogersQ n := by
  let S := (Finset.Icc 5 43).filter Nat.Prime
  let T := (Finset.Icc 44 1200).filter Nat.Prime
  obtain ⟨hSc, hSw⟩ := rogers_small_prime_sum
  change S.card = 12 at hSc
  change (∑ p ∈ S, rogersReciprocalWeight p) = 8680632 at hSw
  have hTw : (∑ p ∈ T, rogersReciprocalWeight p) ≤ 422757 := rogers_middle_prime_sum
  have hSmall : 300000000 * (∑ p ∈ S, rogersBase (n / p ^ 2)) ≤
      2 * (n * 8680632) + 4800000000 := by
    calc
      _ = ∑ p ∈ S, 300000000 * rogersBase (n / p ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ S, (2 * (n * rogersReciprocalWeight p) + 400000000) := by
        apply Finset.sum_le_sum
        intro p hp
        have h5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hdiv := rogers_scaled_div n p (by omega)
        have hbase := hu (n / p ^ 2)
        omega
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSw, Finset.sum_const,
          nsmul_eq_mul, hSc]
        rfl
  have hMiddle : 100000000 * (∑ p ∈ T, n / p ^ 2) ≤ n * 422757 := by
    calc
      _ = ∑ p ∈ T, 100000000 * (n / p ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ T, n * rogersReciprocalWeight p := by
        apply Finset.sum_le_sum
        intro p hp
        have h44 : 44 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact rogers_scaled_div n p (by omega)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left n hTw
  have hTail : 1200 * (∑ d ∈ Finset.Icc 1201 n, n / d ^ 2) ≤ n := by
    have h := rogers_tail_bound n n (by omega)
    have h' : (∑ d ∈ Finset.Icc 1201 n, n / d ^ 2) ≤ n / 1200 :=
      (Nat.le_add_right _ (n / n)).trans h
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 1200)).mp h'
    simpa only [Nat.mul_comm 1200] using this
  change rogersBase n ≤ rogersQ n + (∑ p ∈ S, rogersBase (n / p ^ 2)) +
    (∑ p ∈ T, n / p ^ 2) + ∑ d ∈ Finset.Icc 1201 n, n / d ^ 2 at hs
  have hbase := hl n
  omega

-- Every prime whose square divides a positive number up to 12000 is at most 109.
private def rogersPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem rogersPrimes_prime : rogersPrimes.all (fun p => decide p.Prime) = true := by
  decide +kernel

private theorem rogersPrimes_complete : ∀ p : Fin 110, p.val.Prime → p.val ∈ rogersPrimes := by
  decide +kernel

private def rogersSqTest (n : ℕ) : Bool :=
  rogersPrimes.all (fun p => decide (¬p * p ∣ n))

private theorem rogersSqTest_iff {n : ℕ} (hn : 0 < n) (hmax : n ≤ 12000) :
    rogersSqTest n = true ↔ Squarefree n := by
  simp only [rogersSqTest, List.all_eq_true, decide_eq_true_eq, Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hd
    have hs : p * p ≤ n := Nat.le_of_dvd hn hd
    have hlt : p < 110 := by
      by_contra! hge
      have hh := Nat.mul_le_mul hge hge
      omega
    exact h p (rogersPrimes_complete ⟨p, hlt⟩ hp) hd
  · intro h p hp
    exact h p (of_decide_eq_true (List.all_eq_true.mp rogersPrimes_prime p hp))

private theorem rogersQ_step (n : ℕ) :
    rogersQ (n + 1) = if Squarefree (n + 1) then rogersQ n + 1 else rogersQ n := by
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ (Finset.Icc 1 n).filter Squarefree := by simp
  by_cases h : Squarefree (n + 1) <;> simp [rogersQ, hI, Finset.filter_insert, h, hnot]

private def rogersNextCount (n q : ℕ) : ℕ := if rogersSqTest n then q + 1 else q

-- The state holds Q(n). Test the next square-free indicator before passing the new count.
private def rogersScan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, q, final => q == final
  | steps + 1, n, q, final =>
      if rogersSqTest (n + 1) then
        decide (53 * (n + 1) ≤ 88 * (q + 1)) && rogersScan steps (n + 1) (q + 1) final
      else
        decide (53 * (n + 1) ≤ 88 * q) && rogersScan steps (n + 1) q final

private def RogersPiece (l r ql qr : ℕ) : Prop :=
  rogersQ l = ql → rogersQ r = qr ∧ ∀ n, l < n → n ≤ r → 53 * n ≤ 88 * rogersQ n

private theorem rogersScan_sound (steps l q final : ℕ) (hmax : l + steps ≤ 12000)
    (hs : rogersScan steps l q final = true) : RogersPiece l (l + steps) q final := by
  induction steps generalizing l q with
  | zero =>
    simp only [rogersScan, beq_iff_eq] at hs
    intro hq
    exact ⟨by simpa using hq.trans hs, by intro n h₁ h₂; omega⟩
  | succ steps ih =>
    have hstep : rogersScan (steps + 1) l q final =
        (decide (53 * (l + 1) ≤ 88 * rogersNextCount (l + 1) q) &&
          rogersScan steps (l + 1) (rogersNextCount (l + 1) q) final) := by
      simp only [rogersScan, rogersNextCount]
      split <;> rfl
    rw [hstep] at hs
    obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp hs
    intro hq
    have hnext : rogersQ (l + 1) = rogersNextCount (l + 1) q := by
      simp only [rogersQ_step, rogersNextCount, rogersSqTest_iff (n := l + 1) (by omega) (by omega), hq]
    obtain ⟨hend, hall⟩ := ih (l + 1) (rogersNextCount (l + 1) q) (by omega) hrest hnext
    refine ⟨by rwa [show l + (steps + 1) = (l + 1) + steps by omega], ?_⟩
    intro n hln hnr
    by_cases heq : n = l + 1
    · subst n
      rw [hnext]
      exact of_decide_eq_true hfirst
    · exact hall n (by omega) (by omega)

private theorem rogersPiece_check (l r a b : ℕ) (hlr : l ≤ r := by decide)
    (hr : r ≤ 12000 := by decide) (hscan : rogersScan (r - l) l a b = true := by decide +kernel) :
    RogersPiece l r a b := by
  have he : l + (r - l) = r := by omega
  simpa only [he] using (rogersScan_sound (r - l) l a b (by omega) hscan)

private theorem rogersPiece_join {l m r a b c : ℕ}
    (h₁ : RogersPiece l m a b) (h₂ : RogersPiece m r b c) : RogersPiece l r a c := by
  intro hq
  obtain ⟨hm, hleft⟩ := h₁ hq
  obtain ⟨hr, hright⟩ := h₂ hm
  refine ⟨hr, ?_⟩
  intro n hl hn
  by_cases hnm : n ≤ m
  · exact hleft n hl hnm
  · exact hright n (by omega) hn


-- Adjacent blocks share an endpoint count. Each interior integer is tested once.
private theorem rogersThrough176 : RogersPiece 0 176 0 106 :=
  rogersPiece_join
    (rogersPiece_check 0 88 0 55)
    (rogersPiece_check 88 176 55 106)

private theorem rogersBlock1 : RogersPiece 176 1152 106 700 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 176 256 106 157)
        (rogersPiece_check 256 384 157 232))
      (rogersPiece_join
        (rogersPiece_check 384 512 232 314)
        (rogersPiece_check 512 640 314 389)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 640 768 389 468)
        (rogersPiece_check 768 896 468 544))
      (rogersPiece_join
        (rogersPiece_check 896 1024 544 624)
        (rogersPiece_check 1024 1152 624 700)))

private theorem rogersBlock2 : RogersPiece 1152 2176 700 1322 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 1152 1280 700 778)
        (rogersPiece_check 1280 1408 778 860))
      (rogersPiece_join
        (rogersPiece_check 1408 1536 860 937)
        (rogersPiece_check 1536 1664 937 1017)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 1664 1792 1017 1090)
        (rogersPiece_check 1792 1920 1090 1166))
      (rogersPiece_join
        (rogersPiece_check 1920 2048 1166 1245)
        (rogersPiece_check 2048 2176 1245 1322)))

private theorem rogersBlock3 : RogersPiece 2176 3200 1322 1947 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 2176 2304 1322 1400)
        (rogersPiece_check 2304 2432 1400 1479))
      (rogersPiece_join
        (rogersPiece_check 2432 2560 1479 1557)
        (rogersPiece_check 2560 2688 1557 1635)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 2688 2816 1635 1713)
        (rogersPiece_check 2816 2944 1713 1789))
      (rogersPiece_join
        (rogersPiece_check 2944 3072 1789 1869)
        (rogersPiece_check 3072 3200 1869 1947)))

private theorem rogersBlock4 : RogersPiece 3200 4224 1947 2569 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 3200 3328 1947 2026)
        (rogersPiece_check 3328 3456 2026 2105))
      (rogersPiece_join
        (rogersPiece_check 3456 3584 2105 2181)
        (rogersPiece_check 3584 3712 2181 2259)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 3712 3840 2259 2335)
        (rogersPiece_check 3840 3968 2335 2415))
      (rogersPiece_join
        (rogersPiece_check 3968 4096 2415 2491)
        (rogersPiece_check 4096 4224 2491 2569)))

private theorem rogersBlock5 : RogersPiece 4224 5248 2569 3189 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 4224 4352 2569 2647)
        (rogersPiece_check 4352 4480 2647 2724))
      (rogersPiece_join
        (rogersPiece_check 4480 4608 2724 2802)
        (rogersPiece_check 4608 4736 2802 2881)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 4736 4864 2881 2960)
        (rogersPiece_check 4864 4992 2960 3038))
      (rogersPiece_join
        (rogersPiece_check 4992 5120 3038 3113)
        (rogersPiece_check 5120 5248 3113 3189)))

private theorem rogersBlock6 : RogersPiece 5248 6272 3189 3814 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 5248 5376 3189 3267)
        (rogersPiece_check 5376 5504 3267 3345))
      (rogersPiece_join
        (rogersPiece_check 5504 5632 3345 3422)
        (rogersPiece_check 5632 5760 3422 3500)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 5760 5888 3500 3577)
        (rogersPiece_check 5888 6016 3577 3657))
      (rogersPiece_join
        (rogersPiece_check 6016 6144 3657 3736)
        (rogersPiece_check 6144 6272 3736 3814)))

private theorem rogersBlock7 : RogersPiece 6272 7296 3814 4435 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 6272 6400 3814 3891)
        (rogersPiece_check 6400 6528 3891 3970))
      (rogersPiece_join
        (rogersPiece_check 6528 6656 3970 4046)
        (rogersPiece_check 6656 6784 4046 4126)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 6784 6912 4126 4201)
        (rogersPiece_check 6912 7040 4201 4278))
      (rogersPiece_join
        (rogersPiece_check 7040 7168 4278 4356)
        (rogersPiece_check 7168 7296 4356 4435)))

private theorem rogersBlock8 : RogersPiece 7296 8320 4435 5062 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 7296 7424 4435 4514)
        (rogersPiece_check 7424 7552 4514 4590))
      (rogersPiece_join
        (rogersPiece_check 7552 7680 4590 4671)
        (rogersPiece_check 7680 7808 4671 4749)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 7808 7936 4749 4828)
        (rogersPiece_check 7936 8064 4828 4905))
      (rogersPiece_join
        (rogersPiece_check 8064 8192 4905 4982)
        (rogersPiece_check 8192 8320 4982 5062)))

private theorem rogersBlock9 : RogersPiece 8320 9344 5062 5685 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 8320 8448 5062 5138)
        (rogersPiece_check 8448 8576 5138 5217))
      (rogersPiece_join
        (rogersPiece_check 8576 8704 5217 5294)
        (rogersPiece_check 8704 8832 5294 5375)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 8832 8960 5375 5450)
        (rogersPiece_check 8960 9088 5450 5528))
      (rogersPiece_join
        (rogersPiece_check 9088 9216 5528 5608)
        (rogersPiece_check 9216 9344 5608 5685)))

private theorem rogersBlock10 : RogersPiece 9344 10368 5685 6307 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 9344 9472 5685 5763)
        (rogersPiece_check 9472 9600 5763 5839))
      (rogersPiece_join
        (rogersPiece_check 9600 9728 5839 5919)
        (rogersPiece_check 9728 9856 5919 5995)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 9856 9984 5995 6073)
        (rogersPiece_check 9984 10112 6073 6149))
      (rogersPiece_join
        (rogersPiece_check 10112 10240 6149 6230)
        (rogersPiece_check 10240 10368 6230 6307)))

private theorem rogersBlock11 : RogersPiece 10368 11392 6307 6923 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 10368 10496 6307 6382)
        (rogersPiece_check 10496 10624 6382 6462))
      (rogersPiece_join
        (rogersPiece_check 10624 10752 6462 6537)
        (rogersPiece_check 10752 10880 6537 6615)))
    (rogersPiece_join
      (rogersPiece_join
        (rogersPiece_check 10880 11008 6615 6692)
        (rogersPiece_check 11008 11136 6692 6769))
      (rogersPiece_join
        (rogersPiece_check 11136 11264 6769 6846)
        (rogersPiece_check 11264 11392 6846 6923)))

private theorem rogersBlock12 : RogersPiece 11392 12000 6923 7293 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_check 11392 11520 6923 7002)
      (rogersPiece_check 11520 11648 7002 7081))
    (rogersPiece_join
      (rogersPiece_check 11648 11776 7081 7156)
      (rogersPiece_join
        (rogersPiece_check 11776 11904 7156 7233)
        (rogersPiece_check 11904 12000 7233 7293)))

private theorem rogersAfter176 : RogersPiece 176 12000 106 7293 :=
  rogersPiece_join
    (rogersPiece_join
      (rogersPiece_join
        (rogersBlock1)
        (rogersPiece_join
          (rogersBlock2)
          (rogersBlock3)))
      (rogersPiece_join
        (rogersBlock4)
        (rogersPiece_join
          (rogersBlock5)
          (rogersBlock6))))
    (rogersPiece_join
      (rogersPiece_join
        (rogersBlock7)
        (rogersPiece_join
          (rogersBlock8)
          (rogersBlock9)))
      (rogersPiece_join
        (rogersBlock10)
        (rogersPiece_join
          (rogersBlock11)
          (rogersBlock12))))

private theorem rogers_small (n : ℕ) (hn : n ≤ 12000) :
    53 * n ≤ 88 * rogersQ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp
  · exact ((rogersPiece_join rogersThrough176 rogersAfter176) (by simp [rogersQ])).2 n hp hn

private theorem rogers_at176 : rogersQ 176 = 106 :=
  (rogersThrough176 (by simp [rogersQ])).1

private theorem rogers_density_card (n : ℕ)
    (d : DecidablePred (fun m : ℕ => m ∈ {t : ℕ | Squarefree t})) :
    (@Finset.filter ℕ (fun m => m ∈ {t : ℕ | Squarefree t}) d (Finset.Ioc 0 n)).card =
      rogersQ n := by
  unfold rogersQ
  apply congrArg Finset.card
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Set.mem_ofPred_eq]
  rfl

private theorem rogers_density
    (d : DecidablePred (fun m : ℕ => m ∈ {t : ℕ | Squarefree t}))
    (hl : ∀ n, 53 * n ≤ 88 * rogersQ n) (h176 : rogersQ 176 = 106) :
    @schnirelmannDensity {t : ℕ | Squarefree t} d = 53 / 88 := by
  apply le_antisymm
  · have h := @schnirelmannDensity_le_div {t : ℕ | Squarefree t} d 176 (by decide)
    rw [rogers_density_card 176 d, h176] at h
    calc
      _ ≤ (106 : ℝ) / 176 := h
      _ = 53 / 88 := by norm_num
  · apply (@le_schnirelmannDensity_iff {t : ℕ | Squarefree t} d (53 / 88)).2
    intro n hn
    rw [rogers_density_card n d]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
    have h : (53 : ℝ) * n ≤ 88 * (rogersQ n : ℝ) := by exact_mod_cast hl n
    linarith

theorem Conjectures.Goldbach.R32SdRogersSquarefree : (by
    classical
    exact schnirelmannDensity {n : ℕ | Squarefree n} = 53 / 88 ∧
      ((Finset.Icc 1 176).filter (fun n : ℕ => Squarefree n)).card = 106) := by
  constructor
  · apply rogers_density
    · intro n
      by_cases hn : n ≤ 12000
      · exact rogers_small n hn
      · exact rogers_large n (by omega) (fun x => (rogers_base_bounds x).1)
          (fun x => (rogers_base_bounds x).2) (rogers_sieve n)
    · exact rogers_at176
  · first
    | exact rogers_at176
    | refine Eq.trans ?_ rogers_at176
      unfold rogersQ
      apply congrArg Finset.card
      ext m <;> simp
