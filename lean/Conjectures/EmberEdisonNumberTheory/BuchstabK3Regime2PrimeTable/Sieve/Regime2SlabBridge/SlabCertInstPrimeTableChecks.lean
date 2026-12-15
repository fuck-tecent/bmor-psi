import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstDefs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.Decomposition
import Mathlib.Tactic

namespace BuchstabSwitching.SieveInst.PrimeTable

private def smallPrimes163 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def hasSmallFactor163 (n : ℕ) : Bool :=
  smallPrimes163.any (fun d => d < n && n % d == 0)

private def checkGapRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => hasSmallFactor163 lo && checkGapRange (lo + 1) c

def checkPrimesLoop (prev : ℕ) : List ℕ → Bool × ℕ
  | [] => (true, prev)
  | p :: ps =>
    if prev < p && p < 27000 && !hasSmallFactor163 p &&
        checkGapRange (prev + 1) (p - prev - 1) then
      checkPrimesLoop p ps
    else (false, 0)

def checkPrimesChunks (prev : ℕ) : List (List ℕ) → Bool
  | [] => decide (prev < 27000) && checkGapRange (prev + 1) (27000 - prev - 1)
  | c :: cs => let (ok, nxt) := checkPrimesLoop prev c; ok && checkPrimesChunks nxt cs

private lemma small164_check :
    (List.range 164).all (fun q => q ∈ smallPrimes163 || q < 2 ||
      [2, 3, 5, 7, 11].any (fun d => d < q && q % d == 0)) = true := by decide

private lemma smallPrimes163_ge2 : ∀ d ∈ smallPrimes163, 2 ≤ d := by decide

private lemma prime_of_not_hasSmallFactor163 {n : ℕ} (hn2 : 2 ≤ n) (hn : n < 27000)
    (hsf : hasSmallFactor163 n = false) : n.Prime := by
  by_contra hnp
  have hm_pr := Nat.minFac_prime (by omega : n ≠ 1)
  have hm_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hm_pr))
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt165 : n.minFac < 165 := by nlinarith
  have hm_ne164 : n.minFac ≠ 164 := by
    intro h164
    have hd2 : 2 ∣ n.minFac := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hm_pr).mp hd2
    omega
  have hm_lt164 : n.minFac < 164 := by omega
  have hall := List.all_eq_true.mp small164_check n.minFac (List.mem_range.mpr hm_lt164)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hall
  have hm_mem : n.minFac ∈ smallPrimes163 := by
    rcases hall with (hm | h2) | ⟨d, hdm, hdl, hmod⟩
    · exact hm
    · exact absurd hm_pr.two_le (by omega)
    · have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
        rcases hdm with rfl | rfl | rfl | rfl | rfl <;> omega
      rcases hm_pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  have hbad := List.any_eq_false.mp hsf n.minFac hm_mem
  simp [hm_lt, Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)] at hbad

private lemma hasSmallFactor163_not_prime {n : ℕ} (hsf : hasSmallFactor163 n = true) :
    ¬ n.Prime := by
  intro hpr
  rcases List.any_eq_true.mp hsf with ⟨d, hd_mem, hd_prop⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_prop
  have hd2 := smallPrimes163_ge2 d hd_mem
  rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_prop.2) with rfl | rfl <;> omega

private lemma checkGapRange_sound : ∀ (c lo : ℕ), checkGapRange lo c = true →
    ∀ n : ℕ, lo ≤ n → n < lo + c → ¬ n.Prime := by
  intro c
  induction c with
  | zero => intro lo _ n h1 h2; omega
  | succ c ih =>
    intro lo h n h1 h2
    simp only [checkGapRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact hasSmallFactor163_not_prime h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private lemma checkPrimesLoop_sound : ∀ (ps : List ℕ) (prev : ℕ),
    1 ≤ prev → (checkPrimesLoop prev ps).1 = true →
    prev ≤ (checkPrimesLoop prev ps).2 ∧ ps.Pairwise (· < ·) ∧
      (∀ p ∈ ps, prev < p ∧ p ≤ (checkPrimesLoop prev ps).2 ∧ p < 27000 ∧ p.Prime) ∧
      (∀ n : ℕ, prev < n → n ≤ (checkPrimesLoop prev ps).2 → n ∉ ps → ¬ n.Prime) := by
  intro ps
  induction ps with
  | nil =>
    intro prev _ _
    simp only [checkPrimesLoop]
    exact ⟨le_rfl, List.Pairwise.nil, (fun _ h => by cases h), fun n h1 h2 _ => by omega⟩
  | cons p ps ih =>
    intro prev hprev h
    simp only [checkPrimesLoop] at h
    split_ifs at h with hcond
    · have hres : checkPrimesLoop prev (p :: ps) = checkPrimesLoop p ps := by
        simp only [checkPrimesLoop, hcond, ↓reduceIte]
      rw [hres]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hp_gt, hp_lt⟩, hsf⟩, hgap⟩
      have hp_pr := prime_of_not_hasSmallFactor163 (by omega) hp_lt hsf
      have hrec := ih p (by omega) h
      refine ⟨(hp_gt.le).trans hrec.1,
        List.pairwise_cons.mpr ⟨fun q hq => (hrec.2.2.1 q hq).1, hrec.2.1⟩,
        fun q hq => ?_, fun n hn1 hn2 hn_mem => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hp_gt, hrec.1, hp_lt, hp_pr⟩
        · exact ⟨hp_gt.trans (hrec.2.2.1 q hq).1, (hrec.2.2.1 q hq).2⟩
      · simp only [List.mem_cons, not_or] at hn_mem
        rcases lt_or_gt_of_ne hn_mem.1 with hnp | hpn
        · exact checkGapRange_sound (p - prev - 1) (prev + 1) hgap n (by omega) (by omega)
        · exact hrec.2.2.2 n hpn hn2 hn_mem.2

lemma checkPrimesChunks_sound : ∀ (cs : List (List ℕ)) (prev : ℕ),
    1 ≤ prev → checkPrimesChunks prev cs = true →
    cs.flatten.Pairwise (· < ·) ∧
      (∀ p ∈ cs.flatten, prev < p ∧ p < 27000 ∧ p.Prime) ∧
      (∀ n : ℕ, prev < n → n < 27000 → n ∉ cs.flatten → ¬ n.Prime) := by
  intro cs
  induction cs with
  | nil =>
    intro prev _ h
    simp only [checkPrimesChunks, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨List.Pairwise.nil, (fun _ h1 => by cases h1), fun n h1 h2 _ =>
      checkGapRange_sound (27000 - prev - 1) (prev + 1) h.2 n (by omega) (by omega)⟩
  | cons c cs ih =>
    intro prev hprev h
    simp only [checkPrimesChunks, Bool.and_eq_true] at h
    have hloop := checkPrimesLoop_sound c prev hprev h.1
    have hrec := ih (checkPrimesLoop prev c).2 (hprev.trans hloop.1) h.2
    refine ⟨?_, fun p hp => ?_, fun n h1 h2 hmem => ?_⟩
    · simp only [List.flatten_cons]
      exact List.pairwise_append.mpr ⟨hloop.2.1, hrec.1, fun a ha b hb =>
        lt_of_le_of_lt (hloop.2.2.1 a ha).2.1 (hrec.2.1 b hb).1⟩
    · simp only [List.flatten_cons, List.mem_append] at hp
      exact hp.elim (fun h => ⟨(hloop.2.2.1 p h).1, (hloop.2.2.1 p h).2.2⟩)
        (fun h => ⟨lt_of_le_of_lt hloop.1 (hrec.2.1 p h).1, (hrec.2.1 p h).2⟩)
    · simp only [List.flatten_cons, List.mem_append, not_or] at hmem
      exact (le_or_gt n (checkPrimesLoop prev c).2).elim
        (fun hn => hloop.2.2.2 n h1 hn hmem.1) (fun hn => hrec.2.2 n hn h2 hmem.2)

lemma checkPrimesLoop_append_ok {xs ys : List ℕ} {prev mid last : ℕ}
    (hxs : checkPrimesLoop prev xs = (true, mid))
    (hys : checkPrimesLoop mid ys = (true, last)) :
    checkPrimesLoop prev (xs ++ ys) = (true, last) := by
  revert prev
  induction xs with
  | nil =>
    intro prev hxs
    have h : prev = mid := congrArg Prod.snd hxs
    simpa only [List.nil_append, h] using hys
  | cons p ps ih =>
    intro prev hxs
    simp only [checkPrimesLoop] at hxs
    split at hxs
    · rename_i hpass
      rw [List.cons_append, checkPrimesLoop, if_pos hpass]
      apply ih
      exact hxs
    · cases hxs

lemma checkPrimesChunks_cons_ok {prev mid : ℕ} {ps : List ℕ} {rest : List (List ℕ)}
    (h : checkPrimesLoop prev ps = (true, mid))
    (hrest : checkPrimesChunks mid rest = true) :
    checkPrimesChunks prev (ps :: rest) = true := by
  rw [checkPrimesChunks, h]
  exact hrest

lemma checkPrimesChunks_tail_ok : checkPrimesChunks 26993 [] = true := by decide

end BuchstabSwitching.SieveInst.PrimeTable
