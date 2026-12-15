import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Escape47

def checkRow (start digits i : ℕ) : Bool :=
  let f := digits / 2048 ^ i % 2048 + 2
  let p := 99165 + 646 * (start + i)
  (p % f == 0) || ((1460608 - p) % f == 0)

def checkBlock (start digits : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => checkRow start digits i && checkBlock start digits i

theorem row_ok {start digits len i : ℕ} (h : checkBlock start digits len = true)
    (hi : i < len) : checkRow start digits i = true := by
  induction len with
  | zero => omega
  | succ m ih =>
    rw [checkBlock, Bool.and_eq_true] at h
    by_cases e : i = m
    · subst i
      exact h.1
    · exact ih h.2 (by omega)

theorem excludeBlock (start digits : ℕ) (h : checkBlock start digits 40 = true)
    (j : ℕ) (hj : j < 400) (lo : start ≤ j) (hi : j < start + 40)
    (hp : Nat.Prime (99165 + 646 * j))
    (hq : Nat.Prime (1460608 - (99165 + 646 * j))) : False := by
  have hr := row_ok (i := j - start) h (by omega)
  unfold checkRow at hr
  dsimp only at hr
  rw [Nat.add_sub_of_le lo, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hr
  rcases hr with h₁ | h₂
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h₁) (by omega) (by omega) hp
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h₂) (by omega) (by omega) hq

theorem block0 : checkBlock 0 1388365941686142536526159259837250236777452090442585627855655075620445106682681597283206048530754977228669370255641250866076321793 40 = true := by rfl

theorem block40 : checkBlock 40 1387014743285779353418326748997657439279263469804733847506643259743122536784066192535492258824827425652884634847896616757461276673 40 = true := by rfl

theorem block80 : checkBlock 80 12477691007562686954913412164481315282921515618834763706320529882583482554975621213389453037096153909224365093354263735859211667459 40 = true := by rfl

theorem block120 : checkBlock 120 1388365941686142536524489592844773152937401439101933442753125256169710107748708881293489014640809437273685836849761592965685315585 40 = true := by rfl

theorem block160 : checkBlock 160 1387015404341747451053535458244428819018066800034302416604397076400580942421558904706000648310138994925830698167855649277534812161 40 = true := by rfl

theorem block200 : checkBlock 200 203791899771495293422435107092730172633883574166114542002015568377234908861112582359275858779285600631614440644922743090176923273219 40 = true := by rfl

theorem block240 : checkBlock 240 1388365941686142536524673072734052358658366858031433729026587401964082350977746091818510441951839989440628933534361595089908664321 40 = true := by rfl

theorem block280 : checkBlock 280 1387013421173840464651391783834767028844945750076287819078848038618040417468727827465914360271339250103981934406901099396553824257 40 = true := by rfl

theorem block320 : checkBlock 320 6932351494404719383302380771590057930407016119335096089044643865199468537273730094367450049916909098712157135215581371980966791171 40 = true := by rfl

theorem block360 : checkBlock 360 1388365941686142536524507940833724569366881249846601443207823929955789664342133913707336410739442391887029938828677085582887749633 40 = true := by rfl

theorem exclude (j : ℕ) (hj : j < 400)
    (hp : Nat.Prime (99165 + 646 * j))
    (hq : Nat.Prime (1460608 - (99165 + 646 * j))) : False := by
  by_cases b0 : j < 40
  · exact excludeBlock 0 _ block0 j hj (by omega) b0 hp hq
  by_cases b40 : j < 80
  · exact excludeBlock 40 _ block40 j hj (by omega) b40 hp hq
  by_cases b80 : j < 120
  · exact excludeBlock 80 _ block80 j hj (by omega) b80 hp hq
  by_cases b120 : j < 160
  · exact excludeBlock 120 _ block120 j hj (by omega) b120 hp hq
  by_cases b160 : j < 200
  · exact excludeBlock 160 _ block160 j hj (by omega) b160 hp hq
  by_cases b200 : j < 240
  · exact excludeBlock 200 _ block200 j hj (by omega) b200 hp hq
  by_cases b240 : j < 280
  · exact excludeBlock 240 _ block240 j hj (by omega) b240 hp hq
  by_cases b280 : j < 320
  · exact excludeBlock 280 _ block280 j hj (by omega) b280 hp hq
  by_cases b320 : j < 360
  · exact excludeBlock 320 _ block320 j hj (by omega) b320 hp hq
  exact excludeBlock 360 _ block360 j hj (by omega) hj hp hq

theorem forceShift (d : ℕ) (hd : d ≤ 258400)
    (hr : d % 17 = 2 ∨ d % 17 = 15) (hs : d % 19 = 2 ∨ d % 19 = 17)
    (hp : Nat.Prime (99163 + d))
    (hq : Nat.Prime (1460608 - (99163 + d))) : False := by
  have h17 : d % 17 = 2 := by
    rcases hr with h | h
    · exact h
    · exact (Nat.not_prime_of_dvd_of_lt (show 17 ∣ 99163 + d by omega)
        (by omega) (by omega) hp).elim
  have h19 : d % 19 = 2 := by
    rcases hs with h | h
    · exact h
    · exact (Nat.not_prime_of_dvd_of_lt (show 19 ∣ 99163 + d by omega)
        (by omega) (by omega) hp).elim
  clear hr hs
  have h2 : 2 ∣ d - 2 := by
    have he := hp.eq_two_or_odd
    clear h17 h19
    omega
  have h17d : 17 ∣ d - 2 := by
    clear h2 h19
    omega
  have h19d : 19 ∣ d - 2 := by
    clear h2 h17 h17d
    omega
  have hm : 646 ∣ d - 2 :=
    (show Nat.Coprime 2 323 by decide).mul_dvd_of_dvd_of_dvd h2
      ((show Nat.Coprime 17 19 by decide).mul_dvd_of_dvd_of_dvd h17d h19d)
  have hge : 2 ≤ d := by omega
  clear h17 h19 h2 h17d h19d
  obtain ⟨j, hj⟩ := hm
  have e : 99163 + d = 99165 + 646 * j := by omega
  rw [e] at hp hq
  exact exclude j (by omega) hp hq

end Escape47

theorem Conjectures.Cuts.Refutebb7c7048f8507940318108e0 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∀ r ∈ Finset.Icc 3 k, ∀ s ∈ Finset.Icc (r+1) k, Nat.Prime r → Nat.Prime s →
          ∀ x ∈ Finset.Icc 5 (k^4), Odd x → r ∣ x*(n-x) → s ∣ x*(n-x) →
            ∃ d ∈ Finset.Icc 1 (2*r*s*k^2),
              (d % r = 2 ∨ d % r = r-2) ∧ (d % s = 2 ∨ d % s = s-2) ∧
              x+d < n ∧ Nat.Prime (x+d) ∧ Nat.Prime (n-(x+d))) := by
  intro h
  have h17 : 17 ∣ 99163 * (1460608 - 99163 : ℕ) :=
    dvd_mul_of_dvd_right (show 17 ∣ (1460608 - 99163 : ℕ) from ⟨80085, rfl⟩) _
  have h19 : 19 ∣ 99163 * (1460608 - 99163 : ℕ) :=
    dvd_mul_of_dvd_right (show 19 ∣ (1460608 - 99163 : ℕ) from ⟨71655, rfl⟩) _
  obtain ⟨d, hd, hr, hs, _, hp, hq⟩ :=
    h 20 (by omega) 1460608 (by change 1048576 ≤ 1460608; omega)
      (by change 1460608 < 2097152; omega) ⟨730304, rfl⟩
      17 (Finset.mem_Icc.mpr (by omega)) 19 (Finset.mem_Icc.mpr (by omega))
      (by decide) (by decide)
      99163 (Finset.mem_Icc.mpr ⟨by omega, by change 99163 ≤ 160000; omega⟩)
      ⟨49581, rfl⟩ h17 h19
  exact Escape47.forceShift d (Finset.mem_Icc.mp hd).2 hr hs hp hq
