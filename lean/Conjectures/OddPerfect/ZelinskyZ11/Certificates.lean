import Conjectures.OddPerfect.ZelinskyZ08.Pair
import Conjectures.OddPerfect.ZelinskyZ11.Bounds

-- Reuse the divisor verifier and Lucas certificates of Dimweaker's Zelinsky Z08.
namespace Z11
open Zed08

def noDivisor (P T c : ℕ) : Bool :=
  testFactors (P*T-(T-P)*3) c fun u => (u+T) % (T-P) != 0

lemma noDivisor_sound {P T m c : ℕ} {xs : List ℕ}
    (h : noDivisor P T c = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m 2 xs) : False := by
  cases xs with
  | nil => have := hs.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
    have hy := (hrest.2.1 y List.mem_cons_self).1
    have hx := (hs.2.1 x List.mem_cons_self).1
    have he := hs.2.2.2
    simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
    have hx' : T < (T-P)*x := by
      rw [Nat.sub_mul]
      rw [Nat.mul_sub_one] at hlt
      omega
    have prod := pairProduct hpt hx' hx hy (hrest.2.1 y List.mem_cons_self).2.2 he
    unfold noDivisor at h
    have bad := testFactors_ok h ((T-P)*x-T) ⟨(T-P)*y-T,prod.symm⟩
    simp [Nat.sub_add_cancel hx'.le] at bad

end Z11

namespace Z11

def hybrid (cert : ℕ → ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T - P
    let lo := max (m+1) (T/D+1) / 2
    let hi := (cap P T ((2*T-1)/D)+1)/2
    if lo + limit < hi then noDivisor P T (cert P) else parityScan 0 P T m
  | r+1, P, T, m =>
    let D := T - P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      !(wheel x) || (3 % Nat.gcd P (x-1) != 0) ||
        hybrid cert limit r (P*x) (T*(x-1)) x)
      24 (start/2) ((((r+3)*T-1)/D+1)/2)

lemma hybrid_sound {cert : ℕ → ℕ} {limit r P T m : ℕ} {l : List ℕ}
    (h : hybrid cert limit r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    rw [hybrid] at h
    split at h
    · exact noDivisor_sound h hp ht hT hpt hm hs
    · exact parityScan_sound h hp ht hT hpt hm hs
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      obtain ⟨k,hk⟩ := ho
      rw [hybrid] at h
      change x < ((r+3)*T-1)/(T-P)+1 at hu
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [← hk] at hf
      simp only [wheel_prime hx,hg,Bool.not_true,Bool.false_or,bne_self_eq_false] at hf
      exact ih hf (hp.mul (hs.2.1 x List.mem_cons_self).2.1) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

def cleared (b c d : ℕ) : Prop :=
  ∀ xs, ¬ tailOK (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d 4 xs

lemma clear_by_hybrid {b c d limit : ℕ} {cert : ℕ → ℕ}
    (h : hybrid cert limit 2 (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d = true)
    (hp : Odd (3*b*c*d)) (hT : 4 ≤ 4*(b-1)*(c-1)*(d-1))
    (hpt : 3*b*c*d < 4*(b-1)*(c-1)*(d-1)) (hm : 3 ≤ d) : cleared b c d :=
  fun _ => hybrid_sound h hp
    ((((by decide : Even 4).mul_right _).mul_right _).mul_right _) hT hpt hm

end Z11

namespace Z11
open Zed08

-- Large leading factors use a full 96-bit field. The remaining factors
-- use the same variable-length representation as in Zelinsky Z08.
def factors (c : ℕ) : List ℕ :=
  if c % 2 = 1 then unpack 16 (c/2) else
  let p := c/2 % 2^96
  let rest := c/2 / 2^96
  let width := rest % 65536
  let z := rest / 65536
  if pc 8 p (z % 2^width) then p :: unpack 16 (z / 2^width) else []

lemma factors_prime (c : ℕ) : ∀ p ∈ factors c, Nat.Prime p := by
  unfold factors
  split
  · exact unpack_ok _ _
  · dsimp only
    split
    · rename_i hp
      intro p h
      rcases List.mem_cons.mp h with he | he
      · rw [he]
        exact pc_sound hp
      · exact unpack_ok _ _ p he
    · simp

def noPair (P T c : ℕ) : Bool :=
  let D := T-P
  let N := P*T-D*3
  let ps := factors c
  (ps.prod == N) && allDivs (fun u =>
    (u+T) % D != 0 || !wheel ((u+T)/D) || !wheel ((N/u+T)/D)) ps 1

lemma noPair_sound {P T m c : ℕ} {xs : List ℕ}
    (h : noPair P T c = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m 2 xs) : False := by
  cases xs with
  | nil => have := hs.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
    have hy := (hrest.2.1 y List.mem_cons_self).1
    have hx := (hs.2.1 x List.mem_cons_self).1
    have he := hs.2.2.2
    simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
    have hx' : T < (T-P)*x := by
      rw [Nat.sub_mul]
      rw [Nat.mul_sub_one] at hlt
      omega
    have prod := pairProduct hpt hx' hx hy (hrest.2.1 y List.mem_cons_self).2.2 he
    let u := (T-P)*x-T
    let v := (T-P)*y-T
    let N := P*T-(T-P)*3
    have hd := Nat.sub_pos_of_lt hpt
    have hu : 0 < u := Nat.sub_pos_of_lt hx'
    have hN : N = u*v := prod.symm
    have hfst : u+T = (T-P)*x := Nat.sub_add_cancel hx'.le
    have hsnd : N/u+T = (T-P)*y := by
      rw [Nat.div_eq_of_eq_mul_right hu hN]
      exact Nat.sub_add_cancel (hx'.le.trans
        (Nat.mul_le_mul_left _ (hrest.2.1 y List.mem_cons_self).2.2.le))
    unfold noPair at h
    dsimp only at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    have hdv : u ∣ (factors c).prod := h.1.symm ▸ (show u ∣ N from ⟨v,hN⟩)
    have hf := allDivs_ok (factors_prime c) 1 h.2 u hdv
    rw [one_mul] at hf
    change ((u+T) % (T-P) != 0 || !wheel ((u+T)/(T-P)) || !wheel ((N/u+T)/(T-P))) = true at hf
    rw [Nat.mod_eq_zero_of_dvd (show T-P ∣ u+T from ⟨x,hfst⟩),
      Nat.div_eq_of_eq_mul_right hd hfst,Nat.div_eq_of_eq_mul_right hd hsnd,
      wheel_prime hx,wheel_prime hy] at hf
    contradiction

def wideScan (cert : ℕ → ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T - P
    let lo := max (m+1) (T/D+1) / 2
    let hi := (cap P T ((2*T-1)/D)+1)/2
    if lo + limit < hi then noPair P T (cert P) else parityScan 0 P T m
  | r+1, P, T, m =>
    let D := T - P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      !(wheel x) || (3 % Nat.gcd P (x-1) != 0) ||
        wideScan cert limit r (P*x) (T*(x-1)) x)
      24 (start/2) ((((r+3)*T-1)/D+1)/2)

lemma wideScan_sound {cert : ℕ → ℕ} {limit r P T m : ℕ} {l : List ℕ}
    (h : wideScan cert limit r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    rw [wideScan] at h
    split at h
    · exact noPair_sound h hp ht hT hpt hm hs
    · exact parityScan_sound h hp ht hT hpt hm hs
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      obtain ⟨k,hk⟩ := ho
      rw [wideScan] at h
      change x < ((r+3)*T-1)/(T-P)+1 at hu
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [← hk] at hf
      simp only [wheel_prime hx,hg,Bool.not_true,Bool.false_or,bne_self_eq_false] at hf
      exact ih hf (hp.mul (hs.2.1 x List.mem_cons_self).2.1) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

lemma clear_by_wideScan {b c d limit : ℕ} {cert : ℕ → ℕ}
    (h : wideScan cert limit 2 (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d = true)
    (hp : Odd (3*b*c*d)) (hT : 4 ≤ 4*(b-1)*(c-1)*(d-1))
    (hpt : 3*b*c*d < 4*(b-1)*(c-1)*(d-1)) (hm : 3 ≤ d) : cleared b c d :=
  fun _ => wideScan_sound h hp
    ((((by decide : Even 4).mul_right _).mul_right _).mul_right _) hT hpt hm

end Z11

namespace Z11
open Zed08

-- The product of all primes up to 1024 is certified to divide 1024 factorial.
def smallFactors : ℕ := 0xb7d179681be0a7a10ce608f14cffea50afd39a59245bffbdf693d70b90e9f5290e3f3207dfbb1a846ae30dd5a0d15624eb7bbf2afbd475edd69edb0e5ddc2aeb5527f60251e309b8ca6954052ecebde40c7f814e7a8e177184db0f824bcfa569b61e9feb556ac85cb3f9603d84d4027d5e50e4d87eea836597d939d5a417eb50cd1f89b1edad20531561e05ee10dfbd68f9888c7ec39e79b3ad7114ce5331fa90a6f89ab8848a2d994923d086ba0b993c32

lemma factorial_bound {p x j : ℕ} (hp : p.Prime) (h : x + 2^j < p) :
    ¬ p ∣ intervalProduct j x := by
  induction j generalizing x with
  | zero =>
    rw [intervalProduct]
    exact fun hd => (not_le_of_gt h) (Nat.le_of_dvd (by omega) hd)
  | succ j ih =>
    rw [intervalProduct,hp.dvd_mul]
    rw [pow_succ] at h
    exact not_or.mpr ⟨ih (by omega),ih (by omega)⟩

def screened (x : ℕ) : Bool :=
  if x ≤ 1024 then wheel x else Nat.gcd x smallFactors == 1

lemma screened_prime {x : ℕ} (hx : x.Prime) : screened x = true := by
  unfold screened
  split
  · exact wheel_prime hx
  rename_i h
  rw [beq_iff_eq]
  apply hx.coprime_iff_not_dvd.mpr
  intro hd
  have hb : smallFactors ∣ intervalProduct 10 0 := by decide +kernel
  exact factorial_bound hx (by norm_num; omega : 0+2^10 < x) (hd.trans hb)

def fastScan (cert : ℕ → ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T - P
    let lo := max (m+1) (T/D+1) / 2
    let hi := (cap P T ((2*T-1)/D)+1)/2
    if lo + limit < hi then noPair P T (cert P) else parityScan 0 P T m
  | r+1, P, T, m =>
    let D := T - P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      !(screened x) || (3 % Nat.gcd P (x-1) != 0) ||
        fastScan cert limit r (P*x) (T*(x-1)) x)
      24 (start/2) ((((r+3)*T-1)/D+1)/2)

lemma fastScan_sound {cert : ℕ → ℕ} {limit r P T m : ℕ} {l : List ℕ}
    (h : fastScan cert limit r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    rw [fastScan] at h
    split at h
    · exact noPair_sound h hp ht hT hpt hm hs
    · exact parityScan_sound h hp ht hT hpt hm hs
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      obtain ⟨k,hk⟩ := ho
      rw [fastScan] at h
      change x < ((r+3)*T-1)/(T-P)+1 at hu
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [← hk] at hf
      simp only [screened_prime hx,hg,Bool.not_true,Bool.false_or,bne_self_eq_false] at hf
      exact ih hf (hp.mul (hs.2.1 x List.mem_cons_self).2.1) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

lemma clear_by_fastScan {b c d limit : ℕ} {cert : ℕ → ℕ}
    (h : fastScan cert limit 2 (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d = true)
    (hp : Odd (3*b*c*d)) (hT : 4 ≤ 4*(b-1)*(c-1)*(d-1))
    (hpt : 3*b*c*d < 4*(b-1)*(c-1)*(d-1)) (hm : 3 ≤ d) : cleared b c d :=
  fun _ => fastScan_sound h hp
    ((((by decide : Even 4).mul_right _).mul_right _).mul_right _) hT hpt hm

end Z11

namespace Z11
open Zed08

-- The final prime need not be stored. Recover it from the target product.
def decodeRest : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, n, c =>
    let w := c % 8
    if w = 0 then
      if pc 8 n (c/8) then [n] else []
    else
      let b := 2^(7*w)
      let p := c / 8 % b
      let rest := c / 8 / b
      let width := if p ≤ 4294967296 then 0 else rest % 65536
      let t := if p ≤ 4294967296 then rest else rest / 65536
      if pc 8 p (t % (2^width)) then p :: decodeRest k (n/p) (t / (2^width)) else []

lemma rest_prime (k n c : ℕ) : ∀ p ∈ decodeRest k n c, Nat.Prime p := by
  induction k generalizing n c with
  | zero => simp [decodeRest]
  | succ k ih =>
    rw [decodeRest]
    dsimp only
    split
    · split
      · rename_i h
        simpa only [List.mem_singleton,forall_eq] using pc_sound h
      · simp
    · split <;> split
      all_goals
        first
        | exact fun _ h => (List.not_mem_nil h).elim
        | intro p hp
          rcases List.mem_cons.mp hp with h' | h'
          · rw [h']
            rename_i hpc
            exact pc_sound hpc
          · exact ih _ _ _ h'

def decomp (n c : ℕ) := 3 :: decodeRest 32 (n/3) c

lemma decomp_prime (n c : ℕ) : ∀ p ∈ decomp n c, Nat.Prime p := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · decide
  · exact rest_prime _ _ _ p h

def pick (p t a b : ℕ) : ℕ := if p < t then a else b

def excludes (P T c : ℕ) : Bool :=
  let D := T-P
  let N := P*T-D*3
  let ps := decomp N c
  (ps.prod == N) && allDivs (fun u =>
    (u+T) % D != 0 || !screened ((u+T)/D) || !screened ((N/u+T)/D)) ps 1

lemma excludes_sound {P T m c : ℕ} {xs : List ℕ}
    (h : excludes P T c = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m 2 xs) : False := by
  cases xs with
  | nil => have := hs.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds hp ht hT hpt hm hs
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
    have hy := (hrest.2.1 y List.mem_cons_self).1
    have hx := (hs.2.1 x List.mem_cons_self).1
    have he := hs.2.2.2
    simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
    have hx' : T < (T-P)*x := by
      rw [Nat.sub_mul]
      rw [Nat.mul_sub_one] at hlt
      omega
    have prod := pairProduct hpt hx' hx hy (hrest.2.1 y List.mem_cons_self).2.2 he
    let u := (T-P)*x-T
    let v := (T-P)*y-T
    let N := P*T-(T-P)*3
    have hd := Nat.sub_pos_of_lt hpt
    have hu : 0 < u := Nat.sub_pos_of_lt hx'
    have hN : N = u*v := prod.symm
    have hfst : u+T = (T-P)*x := Nat.sub_add_cancel hx'.le
    have hsnd : N/u+T = (T-P)*y := by
      rw [Nat.div_eq_of_eq_mul_right hu hN]
      exact Nat.sub_add_cancel (hx'.le.trans
        (Nat.mul_le_mul_left _ (hrest.2.1 y List.mem_cons_self).2.2.le))
    unfold excludes at h
    dsimp only at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    have hdv : u ∣ (decomp N c).prod := h.1.symm ▸ (show u ∣ N from ⟨v,hN⟩)
    have hf := allDivs_ok (decomp_prime N c) 1 h.2 u hdv
    rw [one_mul] at hf
    change ((u+T) % (T-P) != 0 || !screened ((u+T)/(T-P)) || !screened ((N/u+T)/(T-P))) = true at hf
    rw [Nat.mod_eq_zero_of_dvd (show T-P ∣ u+T from ⟨x,hfst⟩),
      Nat.div_eq_of_eq_mul_right hd hfst,Nat.div_eq_of_eq_mul_right hd hsnd,
      screened_prime hx,screened_prime hy] at hf
    contradiction

def reducedScan (cert : ℕ → ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, T, m =>
    let D := T - P
    let lo := max (m+1) (T/D+1) / 2
    let hi := (cap P T ((2*T-1)/D)+1)/2
    if lo + limit < hi then excludes P T (cert P) else parityScan 0 P T m
  | r+1, P, T, m =>
    let D := T - P
    let start := max (m+1) (T/D+1)
    sweep (fun k =>
      let x := 2*k+1
      !(screened x) || (3 % Nat.gcd P (x-1) != 0) ||
        reducedScan cert limit r (P*x) (T*(x-1)) x)
      24 (start/2) ((((r+3)*T-1)/D+1)/2)

lemma reducedScan_sound {cert : ℕ → ℕ} {limit r P T m : ℕ} {l : List ℕ}
    (h : reducedScan cert limit r P T m = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (hs : tailOK P T m (r+2) l) : False := by
  induction r generalizing P T m l with
  | zero =>
    rw [reducedScan] at h
    split at h
    · exact excludes_sound h hp ht hT hpt hm hs
    · exact parityScan_sound h hp ht hT hpt hm hs
  | succ r ih =>
    cases l with
    | nil => have := hs.2.2.1; simp at this
    | cons x xs =>
      obtain ⟨hl,hu,hlt,hg,hrest⟩ := step_bounds hp ht hT hpt hm hs
      obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
      obtain ⟨k,hk⟩ := ho
      rw [reducedScan] at h
      change x < ((r+3)*T-1)/(T-P)+1 at hu
      have hf := sweep_sound (x := k) h (by omega) (by omega)
      rw [← hk] at hf
      simp only [screened_prime hx,hg,Bool.not_true,Bool.false_or,bne_self_eq_false] at hf
      exact ih hf (hp.mul (hs.2.1 x List.mem_cons_self).2.1) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

lemma clear_by_reducedScan {b c d limit : ℕ} {cert : ℕ → ℕ}
    (h : reducedScan cert limit 2 (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d = true)
    (hp : Odd (3*b*c*d)) (hT : 4 ≤ 4*(b-1)*(c-1)*(d-1))
    (hpt : 3*b*c*d < 4*(b-1)*(c-1)*(d-1)) (hm : 3 ≤ d) : cleared b c d :=
  fun _ => reducedScan_sound h hp
    ((((by decide : Even 4).mul_right _).mul_right _).mul_right _) hT hpt hm

end Z11

namespace Z11
open Zed08

-- Split either of the first two searches at any candidate boundary.
def segment (P T m r a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → ∀ xs, Odd P → Even T → 4 ≤ T → P < T → 3 ≤ m →
    ¬ tailOK P T m (r+3) (x::xs)

lemma joinSegment {P T m r a b c : ℕ} (u : segment P T m r a b)
    (v : segment P T m r b c) : segment P T m r a c := by
  intro x hx hy
  by_cases h : x < b
  · exact u x hx h
  · exact v x (not_lt.mp h) hy

def runSegment (P T r a b limit : ℕ) (cert : ℕ → ℕ) : Bool :=
  sweep (fun k =>
      let x := 2*k+1
      !(screened x) || (3 % Nat.gcd P (x-1) != 0) ||
        reducedScan cert limit r (P*x) (T*(x-1)) x)
    24 (a/2) (b/2)

lemma segment_ok {P T m r a b : ℕ} (limit : ℕ) (cert : ℕ → ℕ)
    (h : runSegment P T r a b limit cert = true) : segment P T m r a b := by
  intro x hl hu xs hp ht hT hpt hm hs
  obtain ⟨_,_,hlt,hg,hrest⟩ := step_bounds (r := r+1) hp ht hT hpt hm hs
  obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
  obtain ⟨k,hk⟩ := ho
  unfold runSegment at h
  have hf := sweep_sound (x := k) h (by omega) (by omega)
  rw [← hk] at hf
  simp only [screened_prime hx,hg,Bool.not_true,Bool.false_or,bne_self_eq_false] at hf
  exact reducedScan_sound hf (hp.mul (hs.2.1 x List.mem_cons_self).2.1) (ht.mul_right _)
    (hT.trans (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) hrest

lemma use_segment {P T m r : ℕ}
    (hd : segment P T m r (max (m+1) (T/(T-P)+1)) (((r+3)*T-1)/(T-P)+1))
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m) (xs : List ℕ) :
    ¬tailOK P T m (r+3) xs := by
  intro h
  cases xs with
  | nil => have := h.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨hl,hu,_⟩ := step_bounds (r := r+1) hp ht hT hpt hm h
    exact hd x hl hu xs hp ht hT hpt hm h

lemma descend {P T m x a b : ℕ}
    (h : segment (P*x) (T*(x-1)) x 0 a b)
    (ha : a = max (x+1) (T*(x-1)/(T*(x-1)-P*x)+1))
    (hb : b = (3*(T*(x-1))-1)/(T*(x-1)-P*x)+1) : segment P T m 1 x (x+1) := by
  intro y hy hz xs hp ht hT hpt hm hs
  have he : y = x := by omega
  subst y
  obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds (r := 2) hp ht hT hpt hm hs
  obtain ⟨_,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
  subst a
  subst b
  exact use_segment h (hp.mul ho) (ht.mul_right _) (hT.trans
    (Nat.le_mul_of_pos_right _ (by omega))) hlt (by omega) xs hrest

lemma finished {b c d a z : ℕ}
    (h : segment (3*b*c*d) (4*(b-1)*(c-1)*(d-1)) d 1 a z)
    (ha : a = max (d+1) ((4*(b-1)*(c-1)*(d-1))/(4*(b-1)*(c-1)*(d-1)-3*b*c*d)+1))
    (hz : z = (4*(4*(b-1)*(c-1)*(d-1))-1)/(4*(b-1)*(c-1)*(d-1)-3*b*c*d)+1)
    (hp : Odd (3*b*c*d)) (hT : 4 ≤ 4*(b-1)*(c-1)*(d-1))
    (hpt : 3*b*c*d < 4*(b-1)*(c-1)*(d-1)) (hm : 3 ≤ d) : cleared b c d := by
  subst a
  subst z
  exact use_segment h hp ((((by decide : Even 4).mul_right _).mul_right _).mul_right _) hT hpt hm

end Z11

namespace Z11

def allGroups : List (ℕ × ℕ × ℕ) :=
  [(5,37,53),
   (5,23,107),
   (5,19,233),
   (5,19,227),
   (5,37,43),
   (5,23,89),
   (5,23,103),
   (5,29,67),
   (5,19,223),
   (7,13,23),
   (5,37,47),
   (5,43,47),
   (5,17,743),
   (5,17,733),
   (5,17,727),
   (5,17,719),
   (5,17,709),
   (5,17,683),
   (5,17,739),
   (5,19,199),
   (5,19,197),
   (7,11,37),
   (5,23,97),
   (5,17,677),
   (5,17,673),
   (5,17,653),
   (5,17,643),
   (5,17,619),
   (5,29,43),
   (5,17,607),
   (7,11,47),
   (7,11,41),
   (5,17,659),
   (5,17,617),
   (5,19,179),
   (5,17,599),
   (5,19,193),
   (5,17,577),
   (5,17,587),
   (5,17,563),
   (5,17,569),
   (5,19,157),
   (5,19,173),
   (5,17,557),
   (5,23,73),
   (5,17,593),
   (5,17,547),
   (7,11,31),
   (5,19,137),
   (5,17,523),
   (5,23,83),
   (5,19,167),
   (5,29,53),
   (5,29,47),
   (5,17,499),
   (5,19,139),
   (5,19,127),
   (5,17,509),
   (5,23,79),
   (5,17,433),
   (5,17,487),
   (5,19,163),
   (5,17,479),
   (5,29,37),
   (5,23,59),
   (5,19,149),
   (5,23,67),
   (5,17,463),
   (5,19,113),
   (5,17,457),
   (5,17,503),
   (5,17,449),
   (5,17,467),
   (5,17,439),
   (5,19,109),
   (5,17,419),
   (5,23,53),
   (5,19,107)]

def outside := pending.filter fun t => decide (t ∉ allGroups)

set_option maxHeartbeats 1200000 in
lemma all_in_pending : allGroups ⊆ pending := by
  intro t ht
  simp only [allGroups,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply List.mem_filter.mpr
    refine ⟨?_,by decide⟩
    rw [live,List.mem_erase_of_ne (by decide),mem_smaller]
    exact ⟨(valid_iff (by decide)).mp (by decide +kernel),by decide⟩

theorem outside_nodup : outside.Nodup := pending_nodup.filter _

theorem outside_count : outside.length = 0 := by
  have he : outside.toFinset = pending.toFinset \ allGroups.toFinset := by
    ext t
    simp only [outside,List.mem_toFinset,List.mem_filter,Finset.mem_sdiff,decide_eq_true_eq]
  have hsub : allGroups.toFinset ⊆ pending.toFinset := by
    intro t ht
    exact List.mem_toFinset.mpr (all_in_pending (List.mem_toFinset.mp ht))
  rw [← List.toFinset_card_of_nodup outside_nodup,he,Finset.card_sdiff_of_subset hsub,
    List.toFinset_card_of_nodup pending_nodup,
    List.toFinset_card_of_nodup (by decide +kernel : allGroups.Nodup),pending_count]
  decide

theorem classify_all (h : ∀ b c d, (b,c,d) ∈ allGroups → cleared b c d) : classify := by
  apply classify_pending
  intro b c d hp
  apply h
  by_contra hx
  have bad : (b,c,d) ∈ outside := List.mem_filter.mpr ⟨hp, decide_eq_true hx⟩
  rw [List.length_eq_zero_iff.mp outside_count] at bad
  exact List.not_mem_nil bad

end Z11
