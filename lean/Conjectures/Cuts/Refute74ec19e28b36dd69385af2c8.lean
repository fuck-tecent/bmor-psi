import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace Gn57Witness

def lo (x : ℕ) := x
def hi (x : ℕ) := 4084080 - x

def mass (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: xs => f x * mass f xs

theorem factor (f : ℕ → ℕ) {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    f x ∣ mass f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [mass]
    rcases List.mem_cons.mp hx with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem verified {p m b i : ℕ} (hp : 2 ≤ p) (hs : p < (b+1)^2)
    (hd : p ∣ m) (hc : Nat.factorial b * i % m = 1) : Nat.Prime p := by
  by_contra hn
  have hl : p.minFac ≤ b := by
    by_contra! h
    exact (Nat.not_lt_of_le ((Nat.pow_le_pow_left h 2).trans
      (Nat.minFac_sq_le_self (by omega) hn))) hs
  have hm := dvd_trans (Nat.minFac_dvd p) hd
  have ht := (Nat.dvd_mod_iff hm).mpr
    (dvd_mul_of_dvd_left (Nat.dvd_factorial (Nat.minFac_pos p) hl) i)
  rw [hc, Nat.dvd_one, Nat.minFac_eq_one_iff] at ht
  omega

def ordered (b : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (b < x ∧ x ≤ 1979) && ordered x xs

theorem bounds {xs : List ℕ} {b : ℕ} (h : ordered b xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, b < x ∧ x ≤ 1979 := by
  induction xs generalizing b with
  | nil => simp
  | cons y ys ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd, hy⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun he => (lt_irrefl y) (hy y he).1, nd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · exact h.1
    · exact ⟨lt_trans h.1.1 (hy x he).1, (hy x he).2⟩

def blocks : ℕ → ℕ
  | 0 => Nat.factorial 21
  | k+1 => blocks k * Nat.ascFactorial (21 + 100*k + 1) 100

theorem blocks_eq (k : ℕ) : blocks k = Nat.factorial (21 + 100*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blocks, ih, Nat.factorial_mul_ascFactorial, Nat.mul_succ, Nat.add_assoc]

def points : List ℕ := [53, 61, 79, 83, 101, 127, 149, 167, 173, 179, 181, 197, 199, 227, 251, 263, 293, 311, 317, 331, 349, 359, 379, 383, 389, 409, 421, 443, 449, 461, 509, 523, 541, 547, 569, 571, 593, 601, 617, 643, 653, 659, 661, 701, 709, 719, 739, 773, 811, 827, 829, 839, 857, 877, 881, 919, 937, 983, 991, 997, 1009, 1021, 1087, 1091, 1109, 1171, 1201, 1223, 1231, 1249, 1283, 1291, 1297, 1319, 1321, 1361, 1399, 1429, 1451, 1471, 1481, 1549, 1553, 1567, 1601, 1657, 1667, 1723, 1733, 1747, 1753, 1823, 1831, 1933, 1973, 1979]

theorem loCert : Nat.factorial 45 * 458126153958527755892190060495756661836123215018692017990771617702379996124370906641773376791059596708250964106260059605251520631944073417303274970597614342301515411061242654208954829928209153439046248073469149491162044896435399370194263110927979092285514832769019394525 % (mass lo points) = 1 := by

  rfl

theorem hiCert : Nat.factorial 2021 * 25520428615177377328484030347405356572406808504792341213125593669052165645860420812385912512740054542288074362230856202998438238197482424256412428836392885717917885161901067648201031205287824715439009836561750631332954165743451281913763237457112803489766657192413784873809512715664260111615473588514256044698784442621163345345975264341262594092863886464532761432261187551712384694828173021878546350079106223499001719536642323780233513979879989686485520755863193178604590963742903993471506302330879748891651387805776118017350235356208397969073023684951671135741787716084525579043248020194785605830242513620250859045190464396907684236517 % (mass hi points) = 1 := by
  rw [show 2021 = 21 + 100*20 from rfl, ← blocks_eq]
  rfl

theorem good : points.Nodup ∧ ∀ p ∈ points, 45 < p ∧ p ≤ 1979 :=
  bounds (by rfl)

theorem member {n p : ℕ} (hn : n = 4084080) (hp : p ∈ points) :
    let P := (Finset.Ico 3 n).filter Nat.Prime
    p ∈ P.filter (fun x => n-x ∈ P) := by
  obtain ⟨hl, hu⟩ := good.2 p hp
  have h₁ : Nat.Prime (lo p) :=
    verified (by unfold lo; omega) (by unfold lo; omega) (factor lo hp) loCert
  have h₂ : Nat.Prime (hi p) :=
    verified (by unfold hi; omega) (by unfold hi; omega) (factor hi hp) hiCert
  dsimp only
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, Finset.mem_filter,
    Finset.mem_Ico, hn]
  exact ⟨⟨⟨by omega, by omega⟩, h₁⟩, ⟨by omega, by omega⟩, h₂⟩

theorem ancestor (C : Finset ℕ) (p n : ℕ) (hn : n = 4084080) (hp : p ≤ 1979) :
    (C.filter (fun r => min p 1979 ≤ r ∧ r ≤ max p 1979 ∧
        (r^2 % n < p^2 % n ∨ (p^2 % n = r^2 % n ∧ r < p)))).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨_, hpr, hrq, bad⟩ := Finset.mem_filter.mp hr
  rw [min_eq_left hp] at hpr
  rw [max_eq_right hp] at hrq
  have hu : 1979^2 < n := by omega
  have hl := Nat.pow_le_pow_left hpr 2
  have hs := lt_of_le_of_lt (Nat.pow_le_pow_left hrq 2) hu
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (lt_of_le_of_lt hl hs)] at bad
  omega

theorem lastMem : 1979 ∈ points := by
  have h : 95 < points.length := by change 95 < 96; omega
  exact List.getElem_mem h

theorem size : points.toFinset.card = 96 := by
  rw [List.toFinset_card_of_nodup good.1]
  rfl

end Gn57Witness

open Gn57Witness


theorem Conjectures.Cuts.Refute74ec19e28b36dd69385af2c8 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let A := fun p q : ℕ => ((C.filter (fun r => min p q ≤ r ∧ r ≤ max p q ∧
        (r^2 % n < p^2 % n ∨ (p^2 % n = r^2 % n ∧ r < p)))).card = 0)
      let L := C.filter (fun p => (C.filter (fun q => A p q)).card=1)
      n ≤ 2*k^2*L.card ∧ ∀ q ∈ C,
        (C.filter (fun p => A p q)).card ≤ 4*k) := by
  intro h
  let n : ℕ := 4084080
  have hn : n = 4084080 := rfl
  have ev : Even n := ⟨2042040, by omega⟩
  let P := (Finset.Ico 3 n).filter Nat.Prime
  let C := P.filter (fun p => n-p ∈ P)
  have bound := (h n (by omega) ev).2 1979 (member hn lastMem)
  have logn : Nat.log 2 n = 21 :=
    (Nat.log_eq_iff (Or.inl (by omega))).mpr ⟨by omega, by omega⟩
  have hc : 96 ≤ 4 * (Nat.log 2 n + 1) := by
    rw [← size]
    refine le_trans (Finset.card_le_card ?_) bound
    intro p hp
    have hm := List.mem_toFinset.mp hp
    exact Finset.mem_filter.mpr ⟨member hn hm, ancestor C p n hn (good.2 p hm).2⟩
  omega
