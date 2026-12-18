import Conjectures.OddPerfect.ZelinskyZ08.Jobs

namespace Zed08

theorem jobUpper {P T r x : ℕ} {xs : List ℕ}
    (hpt : P < T) (hpos : 0 < x) (hs : (x::xs).Pairwise (· < ·))
    (hl : (x::xs).length = r) (ht : T * mProd (x::xs) < P * (x::xs).prod) :
    (T-P)*x < r*T := by
  rw [← hl]
  apply upperNext hpt _ hpos ht
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq'
  · exact le_rfl
  · exact ((List.pairwise_cons.mp hs).1 q hq').le

theorem jobBounds {P T m r d lo hi x : ℕ} {xs : List ℕ}
    (hp : Odd P) (ht : Even T) (ht0 : 2 ≤ T) (hpt : P < T)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hd : 0 < d) (hdm : d < m+6)
    (hl : lo ≤ x) (hh : x < hi)
    (hs : (x::xs).Pairwise (· < ·))
    (hpr : ∀ z ∈ x::xs, Nat.Prime z ∧ Odd z ∧ m < z)
    (hlen : (x::xs).length = r) (he : P*(x::xs).prod = T*mProd (x::xs) + d) :
    bot P T m lo ≤ x ∧ x < topB P T r hi ∧ T < (T-P)*x ∧ d % Nat.gcd P T = 0 := by
  obtain ⟨hpx, hxo, hmx⟩ := hpr x List.mem_cons_self
  have hn : xs ≠ [] := by
    intro eq
    rw [eq, List.length_cons, List.length_nil] at hlen
    omega
  have h1 : T < (T-P)*x :=
    lowerNext hp ht ht0 hxo (by omega) (List.pairwise_cons.mp hs).1 hn (by omega)
  have h2 := jobUpper hpt hpx.pos hs hlen (by omega)
  have hdvd : Nat.gcd P T ∣ d := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right P T) (mProd (x::xs)))).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left P T) _
  refine ⟨?_, ?_, h1, Nat.mod_eq_zero_of_dvd hdvd⟩
  · exact max_le hl (max_le hmx (Nat.div_lt_of_lt_mul h1))
  · apply lt_min hh
    apply Nat.succ_le_succ
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpt)).mpr
    rw [mul_comm]
    omega

theorem jobStep {P T m r d x : ℕ} {xs : List ℕ}
    (hp : Odd P) (ht : Even T) (ht0 : 2 ≤ T) (hm : 2 ≤ m)
    (hr : 3 ≤ r) (hd : 0 < d) (hdm : d < m+6)
    (hs : (x::xs).Pairwise (· < ·))
    (hpr : ∀ z ∈ x::xs, Nat.Prime z ∧ Odd z ∧ m < z)
    (hlen : (x::xs).length = r) (he : P*(x::xs).prod = T*mProd (x::xs) + d)
    (h1 : T < (T-P)*x)
    (h : Job (P*x) (T*(x-1)) x (r-1) d 0 ((r-1)*(T*(x-1))+1)) :
    Listed (P*(x::xs).prod) := by
  obtain ⟨_,hxo,hmx⟩ := hpr x List.mem_cons_self
  have hpt' : P*x < T*(x-1) := by
    rw [Nat.sub_mul] at h1
    rw [Nat.mul_sub_one]
    omega
  have ht' : 2 ≤ T*(x-1) := ht0.trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [List.length_cons] at hlen
  rw [List.prod_cons, mProd_cons, ← mul_assoc P, ← mul_assoc T] at he
  rw [List.prod_cons, ← mul_assoc]
  cases xs with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons y ys =>
    obtain ⟨hxy, hs'⟩ := List.pairwise_cons.mp hs
    have hlen' : (y::ys).length = r-1 := by omega
    have hy := hxy y List.mem_cons_self
    have hub := jobUpper hpt' (x := y) (by omega) hs' hlen' (by omega)
    have hlt := Nat.le_mul_of_pos_left y (Nat.sub_pos_of_lt hpt')
    apply h (hp.mul hxo) (ht.mul_right _) ht' hpt' (by omega) (by omega) hd
      (by omega) y ys (Nat.zero_le _) (by omega) hs' _ hlen' he
    intro z hz
    obtain ⟨hzp,hzo,_⟩ := hpr z (List.mem_cons_of_mem _ hz)
    exact ⟨hzp,hzo,hxy z hz⟩

theorem extendJob (P T m r d lo hi x : ℕ)
    (hx : bot P T m lo = x) (hu : topB P T r hi ≤ x+1) (hr : 3 ≤ r)
    (h : Job (P*x) (T*(x-1)) x (r-1) d 0 ((r-1)*(T*(x-1))+1)) :
    Job P T m r d lo hi := by
  intro hp ht ht0 hpt hm hr' hd hdm z xs hl hh hs hpr hlen he
  obtain ⟨hl',hh',h1,_⟩ := jobBounds hp ht ht0 hpt hm hr' hd hdm hl hh hs hpr hlen he
  have hxz : z = x := by omega
  subst z
  exact jobStep hp ht ht0 hm hr hd hdm hs hpr hlen he h1 h

theorem runB_ok (C : ℕ → ℕ) (fuel P T m r d lo hi : ℕ)
    (h : runB C fuel P T m r d lo hi = true) : Job P T m r d lo hi := by
  induction fuel generalizing P T m r d lo hi with
  | zero => simp [runB] at h
  | succ fuel ih =>
    intro hp ht ht0 hpt hm hr hd hdm x xs hl hh hs hpr hlen he
    obtain ⟨hl',hh',h1,hgcd⟩ := jobBounds hp ht ht0 hpt hm hr hd hdm hl hh hs hpr hlen he
    have hlu := lt_of_le_of_lt hl' hh'
    obtain ⟨hpx,hxo,hmx⟩ := hpr x List.mem_cons_self
    rw [runB] at h
    dsimp only at h
    rw [if_neg (not_le_of_gt hlu), if_neg (not_not.mpr hgcd)] at h
    by_cases h2 : r = 2
    · rw [if_pos h2] at h
      have hxl : xs.length = 1 := by rw [List.length_cons] at hlen; omega
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hxl
      have hpy := (hpr y (by simp)).1
      have hxy := (List.pairwise_cons.mp hs).1 y (by simp)
      simp only [List.prod_cons, List.prod_nil, mProd_cons, show mProd [] = 1 from rfl,
        mul_one] at he ⊢
      exact pairB_ok h hpt h1 hpx hpy hmx hxy he
    rw [if_neg h2] at h
    by_cases hsplit : bot P T m lo+1 < topB P T r hi
    · rw [if_pos hsplit, Bool.and_eq_true] at h
      by_cases hxv : x < (bot P T m lo + topB P T r hi)/2
      · exact ih _ _ _ _ _ _ _ h.1 hp ht ht0 hpt hm hr hd hdm x xs hl' hxv hs hpr hlen he
      · exact ih _ _ _ _ _ _ _ h.2 hp ht ht0 hpt hm hr hd hdm x xs
          (not_lt.mp hxv) hh' hs hpr hlen he
    have hb : bot P T m lo = x := by omega
    rw [if_neg hsplit, hb, if_pos (couldPrime_ok hpx)] at h
    exact jobStep hp ht ht0 hm (by omega) hd hdm hs hpr hlen he h1 (ih _ _ _ _ _ _ _ h)

end Zed08
