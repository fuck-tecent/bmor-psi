import Mathlib

namespace Prime21

-- Fast certified primality test for ALL x < 2,100,000 (since 1451^2 = 2,105,401 > 2,100,000)
-- Balanced binary search over odd divisors d = 2*k + 3 for k in [0, 1024), depth = 10 -> ZERO maxRecDepth!
private def noDivRange (x : ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
    let d := 2 * lo + 3
    decide (x < d * d) || decide (x % d ≠ 0)
  | dep + 1, lo =>
    let half := 1 <<< dep
    let dMid := 2 * (lo + half) + 3
    if !noDivRange x dep lo then false
    else if x < dMid * dMid then true
    else noDivRange x dep (lo + half)

def isPrime21 (x : ℕ) : Bool :=
  if x < 2 then false
  else if x = 2 then true
  else if x % 2 = 0 then false
  else noDivRange x 10 0

private lemma noDivRange_sound (x dep lo : ℕ) (h : noDivRange x dep lo = true) :
    ∀ k, lo ≤ k → k < lo + (1 <<< dep) → let d := 2 * k + 3; d * d ≤ x → x % d ≠ 0 := by
  induction dep generalizing lo with
  | zero =>
    intro k hk1 hk2 d hsq
    have hk : k = lo := by
      have : (1 <<< 0 : ℕ) = 1 := rfl
      omega
    subst hk
    simp only [noDivRange, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | hne
    · dsimp only [d] at hsq; omega
    · exact hne
  | succ dep ih =>
    intro k hk1 hk2 d hsq
    simp only [noDivRange] at h
    have hpow : (1 <<< (dep + 1) : ℕ) = (1 <<< dep) + (1 <<< dep) := by
      simp [Nat.shiftLeft_eq]; ring
    by_cases hL : noDivRange x dep lo = true
    · simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hside : k < lo + (1 <<< dep)
      · exact ih lo hL k hk1 hside hsq
      · by_cases hcut : x < (2 * (lo + (1 <<< dep)) + 3) * (2 * (lo + (1 <<< dep)) + 3)
        · have : 2 * (lo + (1 <<< dep)) + 3 ≤ 2 * k + 3 := by omega
          have : (2 * (lo + (1 <<< dep)) + 3) * (2 * (lo + (1 <<< dep)) + 3) ≤ d * d :=
            Nat.mul_le_mul this this
          omega
        · simp only [hcut, ↓reduceIte] at h
          exact ih (lo + (1 <<< dep)) h k (by omega) (by omega) hsq
    · have hLf : noDivRange x dep lo = false := Bool.eq_false_iff.mpr hL
      simp [hLf] at h

private lemma noDivRange_complete (x dep lo : ℕ)
    (h : ∀ k, lo ≤ k → k < lo + (1 <<< dep) → let d := 2 * k + 3; d * d ≤ x → x % d ≠ 0) :
    noDivRange x dep lo = true := by
  induction dep generalizing lo with
  | zero =>
    have h0 := h lo (le_refl lo) (by simp [Nat.shiftLeft_eq])
    simp only [noDivRange, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hlt : x < (2 * lo + 3) * (2 * lo + 3)
    · exact Or.inl hlt
    · exact Or.inr (h0 (by omega))
  | succ dep ih =>
    have hpow : (1 <<< (dep + 1) : ℕ) = (1 <<< dep) + (1 <<< dep) := by
      simp [Nat.shiftLeft_eq]; ring
    have hL : noDivRange x dep lo = true :=
      ih lo (fun k hk1 hk2 => h k hk1 (by omega))
    simp only [noDivRange, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcut
    · rfl
    · exact ih (lo + (1 <<< dep)) (fun k hk1 hk2 => h k (by omega) (by omega))

theorem isPrime21_iff (x : ℕ) (hx : x < 4200000) : isPrime21 x = true ↔ Nat.Prime x := by
  unfold isPrime21
  split_ifs with h1 h2 h3
  · constructor
    · intro h; simp at h
    · intro hp; have := hp.two_le; omega
  · subst h2; exact ⟨fun _ => Nat.prime_two, fun _ => rfl⟩
  · constructor
    · intro h; simp at h
    · intro hp
      have hdvd : 2 ∣ x := Nat.dvd_of_mod_eq_zero h3
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  · constructor
    · intro h
      have hnd := noDivRange_sound x 10 0 h
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
      have hmin : Nat.minFac x ∣ x := Nat.minFac_dvd x
      have hmf_le : Nat.minFac x ≤ m := Nat.minFac_le_of_dvd hm2 hdvd
      have hmf_prime : Nat.Prime (Nat.minFac x) := Nat.minFac_prime (by omega)
      have hmf_sq : Nat.minFac x * Nat.minFac x ≤ x := by
        have hcomp : ¬ Nat.Prime x := fun hp => by
          rcases hp.eq_one_or_self_of_dvd m hdvd with h0 | h0 <;> omega
        have := Nat.minFac_sq_le_self (by omega) hcomp; rwa [sq] at this
      have hmf_ne2 : Nat.minFac x ≠ 2 := by
        intro heq; rw [heq] at hmin; exact h3 (Nat.mod_eq_zero_of_dvd hmin)
      have hmf_odd : Nat.minFac x % 2 = 1 := by
        rcases hmf_prime.eq_two_or_odd with heq | hodd
        · exact absurd heq hmf_ne2
        · exact hodd
      have hmf_ge3 : 3 ≤ Nat.minFac x := by have := hmf_prime.two_le; omega
      have hmf_lt : Nat.minFac x < 2051 := by
        by_contra hge
        have : 2051 * 2051 ≤ Nat.minFac x * Nat.minFac x := Nat.mul_le_mul (by omega) (by omega)
        omega
      let k := (Nat.minFac x - 3) / 2
      have hk_eq : 2 * k + 3 = Nat.minFac x := by omega
      have hk_lt : k < 0 + (1 <<< 10) := by
        have : (1 <<< 10 : ℕ) = 1024 := rfl
        omega
      have hne := hnd k (Nat.zero_le k) hk_lt (by rw [hk_eq]; exact hmf_sq)
      rw [hk_eq] at hne
      exact hne (Nat.mod_eq_zero_of_dvd hmin)
    · intro hp
      apply noDivRange_complete
      intro k _ _ d hsq hmod
      have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h0 | h0
      · omega
      · have : 3 ≤ d := by omega
        have : d * 3 ≤ d * d := Nat.mul_le_mul_left d this
        omega

end Prime21


namespace AliquotStripRefute

private def N : ℕ := 68438
private def M : ℕ := 1000000

private def witnesses : List (ℕ × ℕ) := [
  (44287, 661), (44301, 14767), (44305, 8861), (44317, 6331), (44325, 14775), (44329, 457), (44331, 14777), (44335, 8867),
  (44341, 4031), (44347, 727), (44355, 14785), (44361, 14787), (44367, 14789), (44377, 223), (44389, 0), (44395, 8879),
  (44409, 14803), (44415, 14805), (44419, 1033), (44431, 283), (44437, 1201), (44445, 14815), (44457, 14819), (44461, 257),
  (44467, 839), (44481, 14827), (44509, 947), (44521, 211), (44527, 6361), (44529, 14843), (44539, 4049), (44545, 8909),
  (44551, 3427), (44559, 14853), (44565, 14855), (44569, 6367), (44581, 409), (44605, 8921), (44607, 14869), (44611, 6373),
  (44619, 14873), (44625, 14875), (44637, 14879), (44649, 14883), (44665, 8933), (44671, 4061), (44677, 1039), (44685, 14895),
  (44691, 14897), (44695, 8939), (44697, 14899), (44719, 227), (44749, 613), (44751, 14917), (44761, 2633), (44767, 503),
  (44769, 14923), (44775, 14925), (44805, 14935), (44809, 0), (44811, 14937), (44815, 8963), (44829, 14943), (44835, 14945),
  (44839, 0), (44845, 8969), (44857, 1447), (44871, 14957), (44875, 8975), (44877, 14959), (44881, 1213), (44889, 14963),
  (44899, 761), (44901, 14967), (44907, 14969), (44929, 251), (44941, 3457), (44965, 8993), (44979, 14993), (44991, 14997),
  (45007, 0), (45021, 15007), (45039, 15013), (45067, 4097), (45069, 15023), (45081, 15027), (45099, 15033), (45105, 15035),
  (45111, 15037), (45117, 15039), (45127, 0), (45141, 15047), (45145, 9029), (45147, 15049), (45159, 15053), (45169, 2657),
  (45187, 619), (45211, 1559), (45229, 1459), (45235, 9047), (45237, 15079), (45241, 6463), (45249, 15083), (45265, 9053),
  (45271, 2663), (45279, 15093), (45295, 9059), (45307, 0), (45321, 15107), (45339, 15113), (45351, 15117), (45357, 15119),
  (45367, 6481), (45375, 15125), (45379, 1973), (45381, 15127), (45385, 9077), (45397, 4127), (45399, 15133), (45409, 6487),
  (45411, 15137), (45417, 15139), (45421, 857), (45427, 0), (45435, 15145), (45445, 9089), (45465, 15155), (45475, 9095),
  (45477, 15159), (45495, 15165), (45501, 15167), (45517, 1979), (45531, 15177), (45537, 15179), (45561, 15187), (45567, 15189),
  (45577, 6511), (45579, 15193), (45585, 15195), (45621, 15207), (45627, 15209), (45631, 0), (45651, 15217), (45655, 9131),
  (45661, 6523), (45669, 15223), (45687, 15229), (45697, 0), (45699, 15233), (45711, 15237), (45717, 15239), (45721, 3517),
  (45729, 15243), (45739, 863), (45741, 15247), (45747, 15249), (45759, 15253), (45769, 1237), (45787, 6541), (45795, 15265),
  (45799, 3523), (45801, 15267), (45817, 0), (45819, 15273), (45825, 15275), (45865, 9173), (45867, 15289), (45871, 6553),
  (45889, 421), (45895, 9179), (45897, 15299), (45907, 1583), (45927, 15309), (45937, 647), (45955, 9191), (45957, 15319),
  (45969, 15323), (45985, 9197), (45991, 4181), (45997, 6571), (46005, 15335), (46029, 15343), (46041, 15347), (46047, 15349),
  (46057, 4187), (46069, 2003), (46071, 15357), (46089, 15363), (46095, 15365), (46131, 15377), (46135, 9227), (46147, 0),
  (46155, 15385), (46159, 1489), (46161, 15387), (46165, 9233), (46167, 15389), (46179, 15393), (46191, 15397), (46209, 15403),
  (46245, 15415), (46249, 6607), (46267, 3559), (46279, 0), (46281, 15427), (46285, 9257), (46291, 6613)
]

private def boundNum (a : ℕ) : ℕ :=
  let den := if a = 0 then 2 else a + 2
  (M + den - 1) / den

-- Walk odd numbers cur = 44285, 44287, ..., 46295 (1006 steps total, no maxRecDepth!)
-- Verifies:
-- 1) every odd d in [44285, 46295] with Prime21.isPrime21 (N - d) matches the head of ws
-- 2) every (d, a) in ws has a = 0 or (1 < a ∧ a < d ∧ d % a = 0)
-- Returns some (count, sum of boundNum a) if all checks pass!
private def scanOdd : ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, _, [] => some (0, 0)
  | 0, _, _ :: _ => none
  | steps + 1, d, ws =>
    if Prime21.isPrime21 (N - d) then
      match ws with
      | [] => none
      | (d', a) :: rest =>
        if d' = d && (a = 0 || (1 < a && a < d && d % a = 0)) then
          match scanOdd steps (d + 2) rest with
          | some (cnt, tot) => some (cnt + 1, tot + boundNum a)
          | none => none
        else none
    else
      scanOdd steps (d + 2) ws

private def checkAll : Bool :=
  match scanOdd 1006 44285 witnesses with
  | some (cnt, tot) => decide (cnt = 207 ∧ 34 * tot ≤ 207 * M)
  | none => false

private lemma checkAll_true : checkAll = true := by
  decide +kernel

private lemma term_bound (d a : ℕ) (hd : 2 ≤ d)
    (ha : a = 0 ∨ (1 < a ∧ a < d ∧ d % a = 0)) :
    (1 : ℚ) / (((∑ x ∈ d.properDivisors, x : ℕ) : ℚ) + 1) ≤ (boundNum a : ℚ) / (M : ℚ) := by
  have h1mem : 1 ∈ d.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd d, by omega⟩
  have hsd_ge : (if a = 0 then 2 else a + 2) ≤ (∑ x ∈ d.properDivisors, x) + 1 := by
    rcases ha with rfl | ⟨ha1, had, hmod⟩
    · simp only [↓reduceIte]
      have h1 : 1 ≤ ∑ x ∈ d.properDivisors, x :=
        Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h1mem
      omega
    · have hne0 : a ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hamem : a ∈ d.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, had⟩
      have hsub : ({1, a} : Finset ℕ) ⊆ d.properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum : (∑ x ∈ ({1, a} : Finset ℕ), x) ≤ ∑ x ∈ d.properDivisors, x :=
        Finset.sum_le_sum_of_subset hsub
      have hpair : ∑ x ∈ ({1, a} : Finset ℕ), x = 1 + a := by
        rw [Finset.sum_pair (by omega)]
      omega
  have hden_pos : 0 < (if a = 0 then 2 else a + 2) := by split_ifs <;> omega
  have hbn : M ≤ boundNum a * (if a = 0 then 2 else a + 2) := by
    unfold boundNum
    set den := if a = 0 then 2 else a + 2
    have h1 : M + den - 1 < ((M + den - 1) / den + 1) * den := by
      have := Nat.lt_div_mul_add (a := M + den - 1) hden_pos
      linarith
    have h2 : ((M + den - 1) / den) * den + den = ((M + den - 1) / den + 1) * den := by ring
    dsimp only
    omega
  have hmul : M ≤ boundNum a * ((∑ x ∈ d.properDivisors, x) + 1) :=
    le_trans hbn (Nat.mul_le_mul_left _ hsd_ge)
  have hMpos : (0 : ℚ) < (M : ℚ) := by unfold M; norm_num
  have hSpos : (0 : ℚ) < ((∑ x ∈ d.properDivisors, x : ℕ) : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ hSpos hMpos, one_mul]
  have hq : (M : ℚ) ≤ (boundNum a : ℚ) * (((∑ x ∈ d.properDivisors, x : ℕ) : ℚ) + 1) := by
    exact_mod_cast hmul
  exact hq

private lemma scanOdd_sound (steps d0 : ℕ) (ws : List (ℕ × ℕ)) (cnt tot : ℕ)
    (hd0_ge : 2 ≤ d0) (hd0_odd : d0 % 2 = 1) (hd0_hi : d0 + 2 * steps ≤ N)
    (h : scanOdd steps d0 ws = some (cnt, tot)) :
    let S := ((Finset.range steps).image (fun i => d0 + 2 * i)).filter (fun d => Prime21.isPrime21 (N - d) = true)
    S.card = cnt ∧
    (∑ d ∈ S, (1 : ℚ) / (((∑ x ∈ d.properDivisors, x : ℕ) : ℚ) + 1)) ≤ (tot : ℚ) / (M : ℚ) := by
  induction steps generalizing d0 ws cnt tot with
  | zero =>
    cases ws with
    | nil =>
      simp only [scanOdd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | cons _ _ => simp [scanOdd] at h
  | succ steps ih =>
    intro S
    have hsplit : ((Finset.range (steps + 1)).image (fun i => d0 + 2 * i)) =
        insert d0 ((Finset.range steps).image (fun i => (d0 + 2) + 2 * i)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => left; omega
        | succ i' => right; exact ⟨i', by omega, by omega⟩
      · rintro (rfl | ⟨i', hi', rfl⟩)
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨i' + 1, by omega, by omega⟩
    have hnotmem : d0 ∉ (Finset.range steps).image (fun i => (d0 + 2) + 2 * i) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i _ heq; omega
    unfold scanOdd at h
    by_cases hp : Prime21.isPrime21 (N - d0) = true
    · simp only [hp, ↓reduceIte] at h
      cases ws with
      | nil => simp at h
      | cons hd rest =>
        rcases hd with ⟨d', a⟩
        simp only at h
        by_cases hchk : (d' = d0 && (a = 0 || (1 < a && a < d0 && d0 % a = 0))) = true
        · simp only [hchk, ↓reduceIte] at h
          cases hrec : scanOdd steps (d0 + 2) rest with
          | none => simp [hrec] at h
          | some res =>
            rcases res with ⟨cnt', tot'⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hcard', hsum'⟩ := ih (d0 + 2) rest cnt' tot' (by omega) (by omega) (by omega) hrec
            have hSeq : S = insert d0 (((Finset.range steps).image (fun i => (d0 + 2) + 2 * i)).filter
                (fun d => Prime21.isPrime21 (N - d) = true)) := by
              show ((Finset.range (steps + 1)).image (fun i => d0 + 2 * i)).filter _ = _
              rw [hsplit, Finset.filter_insert, if_pos hp]
            have hnotmemF : d0 ∉ ((Finset.range steps).image (fun i => (d0 + 2) + 2 * i)).filter
                (fun d => Prime21.isPrime21 (N - d) = true) :=
              fun hm => hnotmem (Finset.mem_filter.mp hm).1
            rw [hSeq, Finset.card_insert_of_notMem hnotmemF, hcard']
            refine ⟨by omega, ?_⟩
            rw [Finset.sum_insert hnotmemF]
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
            have ha : a = 0 ∨ (1 < a ∧ a < d0 ∧ d0 % a = 0) := by
              rcases hchk.2 with h0 | ⟨⟨h1, h2⟩, h3⟩
              · exact Or.inl h0
              · exact Or.inr ⟨h1, h2, h3⟩
            have ht := term_bound d0 a hd0_ge ha
            have hadd : (boundNum a : ℚ) / (M : ℚ) + (tot' : ℚ) / (M : ℚ) =
                ((tot' + boundNum a : ℕ) : ℚ) / (M : ℚ) := by
              push_cast; ring
            linarith
        · simp [hchk] at h
    · simp only [hp, ↓reduceIte] at h
      obtain ⟨hcard', hsum'⟩ := ih (d0 + 2) ws cnt tot (by omega) (by omega) (by omega) h
      have hSeq : S = ((Finset.range steps).image (fun i => (d0 + 2) + 2 * i)).filter
          (fun d => Prime21.isPrime21 (N - d) = true) := by
        show ((Finset.range (steps + 1)).image (fun i => d0 + 2 * i)).filter _ = _
        rw [hsplit, Finset.filter_insert, if_neg hp]
      rw [hSeq]
      exact ⟨hcard', hsum'⟩

end AliquotStripRefute

theorem Conjectures.Cuts.Refute4e6323eb7ed44a199262f760 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let D := P.image (fun p => n-p)
      let s := fun d : ℕ => ∑ x ∈ d.properDivisors, x
      ∀ j : ℕ, j < k →
        let B := D.filter (fun d => n*(k+j) ≤ 2*k*d ∧ 2*k*d < n*(k+j+1))
        (B.card:ℚ) < 2*(k:ℚ) * ∑ d ∈ B, (1:ℚ)/((s d:ℚ)+1)) := by
  intro h
  have h1 := h AliquotStripRefute.N (by unfold AliquotStripRefute.N; omega)
    ⟨34219, by unfold AliquotStripRefute.N; norm_num⟩
    5 (by decide)
  have hk : Nat.log 2 AliquotStripRefute.N + 1 = 17 := by decide
  dsimp only at h1
  rw [hk] at h1
  have hca := AliquotStripRefute.checkAll_true
  unfold AliquotStripRefute.checkAll at hca
  cases hsc : AliquotStripRefute.scanOdd 1006 44285 AliquotStripRefute.witnesses with
  | none => simp [hsc] at hca
  | some res =>
    rcases res with ⟨cnt, tot⟩
    simp only [hsc, decide_eq_true_eq] at hca
    obtain ⟨rfl, htot⟩ := hca
    obtain ⟨hcard, hsum⟩ := AliquotStripRefute.scanOdd_sound 1006 44285
      AliquotStripRefute.witnesses 207 tot (by omega) (by omega)
      (by unfold AliquotStripRefute.N; omega) hsc
    have hBeq : (((Finset.Ico 3 AliquotStripRefute.N).filter Nat.Prime).image
        (fun p => AliquotStripRefute.N - p)).filter
        (fun d => AliquotStripRefute.N * (17 + 5) ≤ 2 * 17 * d ∧ 2 * 17 * d < AliquotStripRefute.N * (17 + 5 + 1)) =
      ((Finset.range 1006).image (fun i => 44285 + 2 * i)).filter
        (fun d => Prime21.isPrime21 (AliquotStripRefute.N - d) = true) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨p, ⟨⟨hp3, hpn⟩, hpp⟩, rfl⟩, hlo, hhi⟩
        have hN : AliquotStripRefute.N = 68438 := rfl
        have hd_lo : 44284 ≤ 68438 - p := by omega
        have hd_hi : 68438 - p ≤ 46296 := by omega
        have hp_odd : p % 2 = 1 := by
          rcases hpp.eq_two_or_odd with rfl | ho
          · omega
          · exact ho
        have hd_odd : (68438 - p) % 2 = 1 := by omega
        have hsub : 68438 - (68438 - p) = p := by omega
        refine ⟨⟨(68438 - p - 44285) / 2, by omega, by omega⟩, ?_⟩
        rw [hN, hsub]
        exact (Prime21.isPrime21_iff p (by omega)).mpr hpp
      · rintro ⟨⟨i, hi, rfl⟩, hprim⟩
        have hN : AliquotStripRefute.N = 68438 := rfl
        rw [hN] at hprim ⊢
        have hpp : Nat.Prime (68438 - (44285 + 2 * i)) :=
          (Prime21.isPrime21_iff _ (by omega)).mp hprim
        refine ⟨⟨68438 - (44285 + 2 * i), ⟨⟨by omega, by omega⟩, hpp⟩, by omega⟩, by omega, by omega⟩
    rw [hBeq] at h1
    rw [hcard] at h1
    have hMpos : (0 : ℚ) < (AliquotStripRefute.M : ℚ) := by unfold AliquotStripRefute.M; norm_num
    have htotQ : (34 : ℚ) * (tot : ℚ) ≤ (207 : ℚ) * (AliquotStripRefute.M : ℚ) := by
      exact_mod_cast htot
    have hfinal : (2 : ℚ) * (17 : ℚ) * ((tot : ℚ) / (AliquotStripRefute.M : ℚ)) ≤ (207 : ℚ) := by
      rw [mul_div_assoc', div_le_iff₀ hMpos]
      linarith
    have hstep : (2 : ℚ) * (17 : ℚ) *
        (∑ d ∈ ((Finset.range 1006).image (fun i => 44285 + 2 * i)).filter
          (fun d => Prime21.isPrime21 (AliquotStripRefute.N - d) = true),
          (1 : ℚ) / (((∑ x ∈ d.properDivisors, x : ℕ) : ℚ) + 1)) ≤
        (2 : ℚ) * (17 : ℚ) * ((tot : ℚ) / (AliquotStripRefute.M : ℚ)) := by
      have : (0 : ℚ) ≤ (2 : ℚ) * (17 : ℚ) := by norm_num
      exact mul_le_mul_of_nonneg_left hsum this
    norm_num at h1 hstep hfinal ⊢
    linarith
