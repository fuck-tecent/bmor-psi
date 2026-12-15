import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Bitwise
namespace Pascal263548
def rep (d v : ℕ) : ℕ → ℕ
 | 0 => v
 | k+1 => let w := rep d v k; w ||| (w <<< (d * 2^k))
def row (d : ℕ) := rep d ((2^d - 1) ^^^ (2^(263548 % d + 1) - 1)) (Nat.log 2 (131774 / d) + 1)
def geM (p : ℕ) : ℕ → ℕ → ℕ
 | _, 0 => (1 <<< 131774) - 1
 | 0, _+1 => 0
 | i+1,j+1 => geM p i (j+1) ||| (row (p^(i+1)) &&& geM p i j)
def mask : List ℕ → ℕ
 | [] => 0
 | x::l => 2^x ||| mask l
def bits := rep 30 (mask [11,17,29]) 13 &&& (geM 2 18 13 ^^^ geM 2 18 14) &&& (geM 3 11 10 ^^^ geM 3 11 11)
def xs : List ℕ := [28091, 28097, 30287, 30359, 30611, 30617, 32471, 32699, 34241, 34259, 34739, 36347, 36431, 36851, 38291, 38297, 38369, 38387, 38549, 47051, 47057, 47789, 48101, 51671, 52151, 54659, 55799, 56771, 56777, 58787, 86447, 86477, 86687, 87449, 87947, 88127, 88751, 89489, 90059, 91547, 91571, 91577, 91781, 91799, 95651, 95657, 95729, 95909, 95927, 95957, 96047, 96161, 96179, 96941, 98249, 99779, 100259, 100337, 100511, 101801, 103907, 104237, 104951, 106151, 106379, 108449, 108767, 109031, 109979, 110057, 110489, 110507, 110531, 110537, 113141, 114107, 114191, 114359, 116627, 117191, 117341, 117599, 117821, 117917, 125789, 125861, 126509, 126599, 128939, 129011, 129017, 130481, 130961]
def ds : List ℕ := [7, 23, 31, 7, 7, 17, 19, 19, 97, 37, 7, 19, 17, 43, 11, 7, 17, 23, 7, 149, 11, 7, 103, 163, 11, 11, 83, 11, 7, 83, 137, 113, 23, 157, 31, 13, 13, 109, 19, 43, 13, 23, 29, 41, 379, 23, 29, 11, 13, 29, 7, 13, 31, 13, 19, 113, 107, 269, 7, 7, 29, 7, 7, 101, 7, 11, 23, 13, 71, 157, 313, 59, 107, 7, 7, 7, 7, 7, 7, 19, 7, 23, 11, 137, 347, 43, 73, 11, 0, 13, 7, 13, 173]
theorem cert : bits = mask xs := by decide +kernel
theorem nd : xs.Nodup := by decide +kernel
open Finset
theorem rep_spec (d v : ℕ) (hv : ∀ x ≥ d, v.testBit x = false) (k x : ℕ) :
    (rep d v k).testBit x = true ↔ x < d * 2^k ∧ v.testBit (x % d) = true := by
  induction k generalizing x with
  | zero =>
    by_cases h : x < d
    · simp [rep,h,Nat.mod_eq_of_lt h]
    · simp [rep,h,hv x (by omega)]
  | succ k ih =>
    rw [rep, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih, pow_succ, ← mul_assoc]
    by_cases h : x ≥ d * 2^k
    · have he : (x - d * 2^k) % d = x % d := by
        conv => rhs; rw [← Nat.sub_add_cancel h, Nat.add_mul_mod_self_left]
      rw [he]
      simp only [h, Nat.not_lt.mpr h, false_and, false_or, true_and,
        show x - d * 2^k < d * 2^k ↔ x < d * 2^k * 2 by omega]
    · simp only [h, false_and, or_false, show x < d * 2^k by omega,
        show x < d * 2^k * 2 by omega]

theorem row_spec {d x : ℕ} (hd : 0 < d) (hx : x < 131774) :
    (row d).testBit x = true ↔ 263548 % d < x % d := by
  have hm := Nat.mod_lt 263548 hd
  have ht := Nat.mod_lt x hd
  have hb : x < d * 2^(Nat.log 2 (131774 / d) + 1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hd]
    exact lt_of_le_of_lt (Nat.div_le_div_right hx.le) (Nat.lt_pow_succ_log_self (by decide) _)
  unfold row
  rw [rep_spec, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  · simp [hb,ht]
  · intro y hy
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,show ¬ y < d by omega,
      show ¬ y < 263548 % d + 1 by omega]

theorem carry {x d : ℕ} (hd : 0 < d) (hx : x < 131774) :
    d ≤ x % d + (263548-x) % d ↔ 263548 % d < x % d := by
  have h : (x % d + (263548-x) % d) % d = 263548 % d := by
    rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_sub_of_le (by omega)]
  have ha := Nat.mod_lt x hd
  have hb := Nat.mod_lt (263548-x) hd
  by_cases he : d ≤ x % d + (263548-x) % d
  · rw [Nat.mod_eq_sub_mod he,Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

def cnt (p i x : ℕ) := ((Ico 1 (i+1)).filter fun j => 263548 % p^j < x % p^j).card

theorem ge_spec {p x : ℕ} (hp : 0 < p) (hx : x < 131774) (i j : ℕ) :
    (geM p i j).testBit x = true ↔ j ≤ cnt p i x := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [geM,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hx]
    | succ j => simp [geM,cnt]
  | succ i ih =>
    cases j with
    | zero => simp [geM,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hx]
    | succ j =>
      rw [geM,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
        row_spec (pow_pos hp _) hx,ih,ih]
      have he : Ico 1 (i+1+1) = insert (i+1) (Ico 1 (i+1)) := by
        ext y
        simp only [mem_Ico,mem_insert]
        omega
      unfold cnt
      rw [he,filter_insert]
      split
      · rw [card_insert_of_notMem (by simp)]
        omega
      · omega

theorem spec {p x : ℕ} (hp : Nat.Prime p) (hx : x < 131774) (i j : ℕ)
    (hi : Nat.log p 263548 < i+1) :
    (geM p i j ^^^ geM p i (j+1)).testBit x = true ↔
    (Nat.choose 263548 x).factorization p = j := by
  rw [Nat.factorization_choose hp (by omega) hi]
  have he : (Ico 1 (i+1)).filter (fun a => p^a ≤ x % p^a + (263548-x) % p^a) =
      (Ico 1 (i+1)).filter (fun a => 263548 % p^a < x % p^a) := by
    ext a
    simp only [mem_filter, carry (pow_pos hp.pos a) hx]
  rw [he,Nat.testBit_xor]
  change _ ↔ cnt p i x = j
  have h := ge_spec hp.pos hx i j
  have g := ge_spec hp.pos hx i (j+1)
  cases h1 : (geM p i j).testBit x <;> cases h2 : (geM p i (j+1)).testBit x <;>
    simp [h1,h2] at h g ⊢ <;> omega

theorem mask_spec (l : List ℕ) (x : ℕ) : (mask l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih => rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := a)]

theorem res {x : ℕ} (hx : x < 131774) :
    Nat.Coprime (x*(263548-x)) 30 ↔ x % 30 ∈ [11,17,29] := by
  have ht : ∀ r : Fin 30, Nat.gcd (r.val * ((58-r.val) % 30)) 30 = 1 ↔
      r.val ∈ [11,17,29] := by decide +kernel
  have he : (263548-x) % 30 = (58-x % 30) % 30 := by omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec,Nat.mul_mod,he,← Nat.gcd_rec,Nat.gcd_comm]
  exact ht ⟨x % 30,by omega⟩

def dom := (Ico 7 131774).filter (fun x => Nat.Coprime (x*(263548-x)) 30)
def vals (x : ℕ) := ((Nat.choose 263548 x).factorization 2, (Nat.choose 263548 x).factorization 3)

theorem exactList (x : ℕ) (hx : x < 131774) :
    x ∈ xs ↔ x ∈ dom ∧ vals x = (13,10) := by
  rw [← mask_spec,← cert]
  unfold bits
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,
    spec Nat.prime_three hx _ _ (by decide +kernel),spec Nat.prime_two hx _ _ (by decide +kernel),
    rep_spec]
  · rw [mask_spec]
    simp only [dom,mem_filter,mem_Ico,res hx,vals,Prod.mk.injEq,List.mem_cons,List.not_mem_nil]
    have h7 : (x % 30 = 11 ∨ x % 30 = 17 ∨ x % 30 = 29 ∨ False) → 7 ≤ x := by
      rintro (h|h|h|h) <;> first | contradiction | omega
    simp only [hx,show x < 30 * 2^13 by omega,true_and,and_true]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨h7 a,a⟩,b,c⟩,fun ⟨⟨_,a⟩,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩
  · intro y hy
    rw [Bool.eq_false_iff,Ne,mask_spec]
    simp only [List.mem_cons,List.not_mem_nil]
    rintro (h|h|h|h) <;> first | contradiction | omega

theorem bound : dom.card ≤ 13179 := by
  have r : ∀ x ∈ dom, x < 131774 ∧ (x % 30 = 11 ∨ x % 30 = 17 ∨ x % 30 = 29) := by
    intro x hx
    obtain ⟨h,g⟩ := mem_filter.mp hx
    have ht := (mem_Ico.mp h).2
    exact ⟨ht,by simpa using (res ht).mp g⟩
  rw [← card_range 13179]
  apply card_le_card_of_injOn (fun x => x / 30 * 3 + x % 30 / 8 - 1)
  · intro x hx
    have := r x hx
    change _ ∈ range _
    rw [mem_range]
    dsimp; omega
  · intro x hx y hy he
    have := r x hx
    have h := r y hy
    dsimp at he
    omega

def valid : List ℕ → List ℕ → Bool
 | [], _ => true
 | _, [] => false
 | x::l, d::m => decide (x < 131774 ∧ (x = 128939 ∨
    (2 ≤ d ∧ ((d < x ∧ d ∣ x) ∨ (d < 263548-x ∧ d ∣ 263548-x))))) && valid l m

theorem valid_spec {l m : List ℕ} (h : valid l m = true) (x : ℕ) (hx : x ∈ l) :
    x < 131774 ∧ (Nat.Prime x → Nat.Prime (263548-x) → x = 128939) := by
  induction l generalizing m with
  | nil => simp at hx
  | cons a l ih =>
    cases m with
    | nil => simp [valid] at h
    | cons d m =>
      rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨h.1.1,fun hp hq => ?_⟩
        rcases h.1.2 with he|⟨hd,⟨hlt,hdiv⟩|⟨hlt,hdiv⟩⟩
        · exact he
        · exact (Nat.not_prime_of_dvd_of_lt hdiv hd hlt hp).elim
        · exact (Nat.not_prime_of_dvd_of_lt hdiv hd hlt hq).elim
      · exact ih h.2 hx

theorem good : valid xs ds = true := by decide +kernel
theorem fiber : dom.filter (fun y => vals y = (13,10)) = xs.toFinset := by
  ext x
  rw [mem_filter,List.mem_toFinset]
  constructor
  · intro h
    exact (exactList x (mem_Ico.mp (mem_filter.mp h.1).1).2).mpr h
  · intro h
    exact (exactList x (valid_spec good x h).1).mp h

theorem small : (xs.toFinset.filter (fun y => Nat.Prime y ∧ Nat.Prime (263548-y))).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  rw [mem_filter,List.mem_toFinset] at ha hb
  exact ((valid_spec good a ha.1).2 ha.2.1 ha.2.2).trans
    ((valid_spec good b hb.1).2 hb.2.1 hb.2.2).symm
end Pascal263548
open Pascal263548

theorem Conjectures.Cuts.Refute32690fd4478b76cbeacebcaa : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let D := (Finset.Ico 7 (n/2)).filter (fun x => Nat.Coprime (x*(n-x)) 30)
      let V := fun x : ℕ => ((Nat.choose n x).factorization 2, (Nat.choose n x).factorization 3)
      let C := fun x : ℕ => D.filter (fun y => V y = V x)
      D.Nonempty ∧ ∀ x ∈ D,
        (D.card ≤ 8*k*(C x).card ∨ ∀ y ∈ D, (C y).card ≤ (C x).card) →
        5*(C x).card ≤ k^2*((C x).filter (fun y => Nat.Prime y ∧ Nat.Prime (n-y))).card) := by
  intro h
  have hx := (exactList 130961 (by decide)).mp (by decide +kernel)
  have hh := (h 263548 (by decide) ⟨131774,rfl⟩).2 130961 hx.1
  let F := dom.filter (fun y => vals y = vals 130961)
  change (dom.card ≤ 8 * Nat.log 2 263548 * F.card ∨ _) →
    5 * F.card ≤ (Nat.log 2 263548)^2 *
      (F.filter (fun y => Nat.Prime y ∧ Nat.Prime (263548-y))).card at hh
  have hf : F = xs.toFinset := by
    unfold F
    rw [hx.2,fiber]
  have hc : F.card = 93 := by
    rw [hf,List.toFinset_card_of_nodup nd]
    rfl
  have hs : (F.filter (fun y => Nat.Prime y ∧ Nat.Prime (263548-y))).card ≤ 1 := by
    rw [hf]
    exact small
  have hl : Nat.log 2 263548 = 18 := by decide +kernel
  rw [hl,hc] at hh
  have he := hh (Or.inl (bound.trans (by decide)))
  omega
