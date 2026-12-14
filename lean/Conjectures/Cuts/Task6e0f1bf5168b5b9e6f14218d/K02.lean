import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Mathlib.Data.Nat.Bitwise
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Mathlib.Data.Nat.Prime.Basic
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
section
namespace CutSound.Fold
open CutSound.Word
theorem nmod_add_mul (a b n : ℕ) : Nat.mod (a + b * n) b = Nat.mod a b := Nat.add_mul_mod_self_left a b n
theorem nmod_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
theorem nmod_add_div (a b : ℕ) : Nat.mod a b + b * (a / b) = a := Nat.mod_add_div a b
theorem nmod_lt (a : ℕ) {b : ℕ} (h : 0 < b) : Nat.mod a b < b := Nat.mod_lt a h
theorem two_pow_modEq_one (K : ℕ) : 2^K ≡ 1 [MOD 2^K-1] := by
  rcases Nat.eq_zero_or_pos (2^K-1) with h|h
  · rw [h]; exact Nat.modEq_zero_iff.mpr (by have := Nat.two_pow_pos K; omega)
  · exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr (dvd_refl _) |>.symm
theorem fold_modEq (x K : ℕ) : Nat.mod x (2^K) + x / 2^K ≡ x [MOD 2^K-1] := by
  have e : Nat.mod x (2^K) + 2^K * (x / 2^K) = x := nmod_add_div x (2^K)
  have h2 : Nat.mod x (2^K) + 1 * (x / 2^K) ≡ Nat.mod x (2^K) + 2^K * (x / 2^K) [MOD 2^K-1] :=
    Nat.ModEq.add_left _ ((two_pow_modEq_one K).symm.mul_right _)
  rw [one_mul, e] at h2
  exact h2
theorem foldE_modEq (x K : ℕ) : (x &&& lowMask K) + (x >>> K) ≡ x [MOD 2^K-1] := by
  rw [and_lowMask, Nat.shiftRight_eq_div_pow]
  exact fold_modEq x K
theorem mersenne_dvd (a b : ℕ) : 2^a - 1 ∣ 2^(a*b) - 1 := by
  have h := Nat.sub_dvd_pow_sub_pow (2^a) 1 b
  rwa [one_pow, ← pow_mul] at h
theorem fold_bound (x L c : ℕ) (h : x < c * 2^L * 2^L) : Nat.mod x (2^L) + x / 2^L < (c + 1) * 2^L := by
  have h1 : Nat.mod x (2^L) < 2^L := nmod_lt x (Nat.two_pow_pos L)
  have h2 : x / 2^L < c * 2^L := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)).mpr h
  nlinarith
def halve (qn : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => strict ((x &&& lowMask (qn <<< k)) + (x >>> (qn <<< k))) fun y => halve qn k y
def norm (qn x : ℕ) : ℕ := (x &&& lowMask qn) + (x >>> qn)
def foldTo (qn hu x : ℕ) : ℕ := norm qn (norm qn (norm qn (halve qn hu x)))
theorem halve_succ (qn k x : ℕ) :
    halve qn (k+1) x = halve qn k (Nat.mod x (2^(qn*2^k)) + x / 2^(qn*2^k)) := by
  rw [halve, strict_eq, Nat.shiftLeft_eq, and_lowMask, Nat.shiftRight_eq_div_pow]
theorem halve_modEq (qn : ℕ) : ∀ (k x : ℕ), halve qn k x ≡ x [MOD 2^qn-1] := by
  intro k
  induction k with
  | zero => intro x; exact Nat.ModEq.refl _
  | succ k ih =>
    intro x
    rw [halve_succ]
    have step := fold_modEq x (qn*2^k)
    exact (ih _).trans (Nat.ModEq.of_dvd (mersenne_dvd qn (2^k)) step)
theorem halve_lt (qn : ℕ) : ∀ (k x c : ℕ), x < c * 2^(qn*2^k) → halve qn k x < (c + k) * 2^qn := by
  intro k
  induction k with
  | zero => intro x c h; simpa [halve] using h
  | succ k ih =>
    intro x c h
    rw [halve_succ]
    have e : 2^(qn*2^(k+1)) = 2^(qn*2^k) * 2^(qn*2^k) := by
      rw [← pow_add]; congr 1; rw [pow_succ]; ring
    have hb := fold_bound x (qn*2^k) c (by rw [e, ← Nat.mul_assoc] at h; exact h)
    have := ih _ (c+1) hb
    have hc : c + 1 + k = c + (k + 1) := by ring
    rwa [hc] at this
theorem norm_modEq (qn x : ℕ) : norm qn x ≡ x [MOD 2^qn-1] := foldE_modEq x qn
theorem norm_eq (qn x : ℕ) : norm qn x = Nat.mod x (2^qn) + x / 2^qn := by
  rw [norm, and_lowMask, Nat.shiftRight_eq_div_pow]
theorem foldTo_modEq (qn hu x : ℕ) : foldTo qn hu x ≡ x [MOD 2^qn-1] :=
  (norm_modEq _ _).trans ((norm_modEq _ _).trans ((norm_modEq _ _).trans (halve_modEq qn hu x)))
theorem norm_small (qn v : ℕ) (hv : v < 2^qn) : norm qn v = v := by
  rw [norm_eq, nmod_of_lt hv, Nat.div_eq_of_lt hv, Nat.add_zero]
theorem norm_lt_of_lt (qn v c : ℕ) (hv : v < c * 2^qn) : norm qn v < 2^qn + c := by
  rw [norm_eq]
  have h1 : Nat.mod v (2^qn) < 2^qn := nmod_lt v (Nat.two_pow_pos qn)
  have h2 : v / 2^qn < c := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos qn)).mpr hv
  omega
theorem norm_lt_two (qn v c : ℕ) (hc : c < 2^qn) (hv : v < 2^qn + c) : norm qn v < 2^qn := by
  by_cases h : v < 2^qn
  · rw [norm_small qn v h]; exact h
  · rw [norm_eq]
    have hp := Nat.two_pow_pos qn
    have hq : v / 2^qn = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have e := nmod_add_div v (2^qn)
    rw [hq] at e ⊢
    omega
theorem foldTo_lt (qn hu x : ℕ) (hq : hu + 2 ≤ 2^qn) (hx : x < 2^(qn*2^hu)) :
    foldTo qn hu x < 2^qn := by
  have h0 := halve_lt qn hu x 1 (by rw [one_mul]; exact hx)
  have h1 := norm_lt_of_lt qn _ (1 + hu) h0
  have h2 := norm_lt_two qn _ (1 + hu) (by omega) h1
  rw [foldTo, norm_small qn _ h2]
  exact h2
theorem halve_zero (qn : ℕ) : ∀ k, halve qn k 0 = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : Nat.mod 0 (2^(qn*2^k)) = 0 := Nat.zero_mod _
    rw [halve_succ, h0, Nat.zero_div, Nat.add_zero, ih]
theorem foldTo_zero (qn hu : ℕ) : foldTo qn hu 0 = 0 := by
  have hn : norm qn 0 = 0 := by
    rw [norm_eq, nmod_of_lt (Nat.two_pow_pos qn), Nat.zero_div]
  rw [foldTo, halve_zero, hn, hn, hn]
theorem foldTo_exact {qn hu x S : ℕ} (hq : hu + 2 ≤ 2^qn) (hx : x < 2^(qn*2^hu))
    (hS : S < 2^qn - 1) (hmod : x ≡ S [MOD 2^qn-1]) (hz : S = 0 → x = 0) :
    foldTo qn hu x = S := by
  have hlt := foldTo_lt qn hu x hq hx
  have hm := (foldTo_modEq qn hu x).trans hmod
  by_cases hv : foldTo qn hu x < 2^qn - 1
  · exact Nat.ModEq.eq_of_lt_of_lt hm hv hS
  ·
    have hveq : foldTo qn hu x = 2^qn - 1 := by omega
    rw [hveq] at hm
    have hS0 : S = 0 := by
      have h0 : 2^qn - 1 ≡ 0 [MOD 2^qn-1] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      exact (Nat.ModEq.eq_of_lt_of_lt (hm.symm.trans h0) hS (by omega))
    have hx0 := hz hS0
    rw [hx0, foldTo_zero] at hveq
    omega
theorem blocks_modEq (qn hu : ℕ) (B : ℕ → ℕ) : packed qn (2^hu) B ≡ total B (2^hu) [MOD 2^qn-1] :=
  word_mod qn (2^hu) B
def rotr (p r x : ℕ) : ℕ := (x >>> r) ||| ((x &&& lowMask r) <<< (p - r))
theorem rotr_eq (p r x : ℕ) (hr : r ≤ p) (hx : x < 2^p) :
    rotr p r x = x / 2^r + Nat.mod x (2^r) * 2^(p-r) := by
  have hlo : x >>> r < 2^(p-r) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr
    rw [← pow_add, Nat.sub_add_cancel hr]
    exact hx
  rw [rotr, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hlo, and_lowMask, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.add_comm]
theorem rotr_modEq (p r x : ℕ) (hr : r ≤ p) (hx : x < 2^p) :
    rotr p r x ≡ x * 2^(p-r) [MOD 2^p-1] := by
  have e : Nat.mod x (2^r) + 2^r * (x / 2^r) = x := nmod_add_div x (2^r)
  have hp : 2^r * 2^(p-r) = 2^p := by rw [← pow_add, Nat.add_sub_of_le hr]
  have h2 : x * 2^(p-r) = Nat.mod x (2^r) * 2^(p-r) + (x / 2^r) * 2^p := by
    rw [← hp]
    conv_lhs => rw [← e]
    ring
  have h1 : (x / 2^r) * 2^p ≡ (x / 2^r) * 1 [MOD 2^p-1] := (two_pow_modEq_one p).mul_left _
  rw [Nat.mul_one] at h1
  rw [rotr_eq p r x hr hx, h2, Nat.add_comm (x / 2^r)]
  exact (Nat.ModEq.add_left _ h1).symm
def red (M : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f+1, x => if M ≤ x then red M f (x - M) else x
theorem red_modEq (M : ℕ) : ∀ (f x : ℕ), red M f x ≡ x [MOD M] := by
  intro f
  induction f with
  | zero => intro x; exact Nat.ModEq.refl _
  | succ f ih =>
    intro x
    rw [red]
    split
    · rename_i h
      have e : x - M + M = x := Nat.sub_add_cancel h
      refine (ih (x - M)).trans ?_
      have h3 : x - M + M ≡ x - M [MOD M] := Nat.add_mod_right (x - M) M
      rw [e] at h3
      exact h3.symm
    · exact Nat.ModEq.refl _
theorem red_lt (M : ℕ) (hM : 0 < M) : ∀ (f x : ℕ), x < (f+1) * M → red M f x < M := by
  intro f
  induction f with
  | zero => intro x h; simpa [red] using h
  | succ f ih =>
    intro x h
    rw [red]
    split
    · rename_i hle
      apply ih
      have : (f + 1 + 1) * M = (f + 1) * M + M := by ring
      omega
    · omega
theorem negFold_modEq (x K : ℕ) :
    ((Nat.mod x (2^K) : ℕ) : ℤ) - ((x / 2^K : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (2:ℤ)^K + 1] := by
  have e : Nat.mod x (2^K) + 2^K * (x / 2^K) = x := nmod_add_div x (2^K)
  have e' : ((Nat.mod x (2^K) : ℕ) : ℤ) + (2:ℤ)^K * ((x / 2^K : ℕ) : ℤ) = (x : ℤ) := by
    exact_mod_cast e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨((x / 2^K : ℕ) : ℤ), ?_⟩
  linear_combination -e'
theorem negFold_nat (x K : ℕ) (h : x / 2^K ≤ 2^K + 1) :
    (((Nat.mod x (2^K) + (2^K + 1) - x / 2^K : ℕ)) : ℤ) ≡ (x : ℤ) [ZMOD (2:ℤ)^K + 1] := by
  have hsub : x / 2^K ≤ Nat.mod x (2^K) + (2^K + 1) := by omega
  have c : (((Nat.mod x (2^K) + (2^K + 1) - x / 2^K : ℕ)) : ℤ) =
      (((Nat.mod x (2^K) : ℕ) : ℤ) - ((x / 2^K : ℕ) : ℤ)) + ((2:ℤ)^K + 1) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  rw [c]
  have h1 : ((2:ℤ)^K + 1) ≡ 0 [ZMOD (2:ℤ)^K + 1] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h2 := (negFold_modEq x K).add h1
  rw [add_zero] at h2
  exact h2
end CutSound.Fold
end
section
namespace CutSound.Swar
open Finset CutSound.Word CutSound.SwarWord
def barrett (C n x d : ℕ) : ℕ := ((x * ((1 <<< 64) / d + 1)) >>> 64) &&& mask C n 40
def laneMin (C n x cap : ℕ) : ℕ :=
  let big := ones C n <<< 60
  let t := x + big - ones C n * cap
  let ge := (t >>> 60) &&& ones C n
  x - (t &&& (ge * lowMask 60))
def reach (F op addr : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let bit := (addr >>> k) &&& op
    let moved := x &&& (bit * lowMask F)
    strict (x - moved + (moved <<< (1 <<< k))) fun y => reach F op addr k y
def dswap (x d m : ℕ) : ℕ :=
  let t := ((x >>> d) ^^^ x) &&& m
  x ^^^ t ^^^ (t <<< d)
def zeroMask (N : ℕ) : ℕ → ℕ
  | 0 => lowMask (1 <<< (N - 1))
  | t+1 => strict (zeroMask N t) fun m => m ^^^ (m <<< (1 <<< (N - 2 - t)))
def swapMask (N A B : ℕ) : ℕ :=
  (lowMask (1 <<< N) - zeroMask N (N - 1 - B)) &&& zeroMask N (N - 1 - A)
def perm (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | ab :: rest, x =>
    strict (dswap x ((1 <<< ab.1) - (1 <<< ab.2)) (swapMask N ab.1 ab.2)) fun y => perm N rest y
def spreadRows (n Q lv : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let lo := x &&& pattern ((1 <<< (k+1)) * Q) (lowMask ((1 <<< k) * n)) (lv - k - 1)
    strict (lo + ((x - lo) <<< ((1 <<< k) * (Q - n)))) fun y => spreadRows n Q lv k y
theorem magic_div {p m b x : ℕ} (hp : 0<p) (hb : 0<b) (lo : b ≤ p*m) (hi : p*m ≤ b+p)
    (small : x*p<b) : (x*m)/b=x/p := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    have stop : x < (x/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    calc
      p*(x*m) = x*(p*m) := by ring
      _ ≤ x*(b+p) := Nat.mul_le_mul_left _ hi
      _ < (x+1)*b := by rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]; omega
      _ ≤ ((x/p+1)*p)*b := Nat.mul_le_mul_right _ stop
      _ = p*((x/p+1)*b) := by ring
  · apply (Nat.le_div_iff_mul_le hb).mpr
    calc
      x/p*b ≤ x/p*(p*m) := Nat.mul_le_mul_left _ lo
      _ = (x/p*p)*m := by ring
      _ ≤ x*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
theorem barrett_eq {C n d : ℕ} (hC : 104 ≤ C) (hd : 0 < d) (hd32 : d < 2^32) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2^32) : barrett C n (packed C n f) d = packed C n (fun i => f i / d) := by
  have wp : 0 < C := by omega
  have hq := nmod_add_div (2^64) d
  have hql := nmod_lt (2^64) hd
  have hm1 : 2^64 ≤ d * (2^64 / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hm2 : d * (2^64 / d + 1) ≤ 2^64 + d := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hmle : 2^64 / d + 1 ≤ 2^64 + 1 := by
    have := Nat.div_le_self (2^64) d
    omega
  have fit : Fits C n (fun i => f i * (2^64 / d + 1)) := by
    intro i hi
    show f i * (2^64 / d + 1) < 2^C
    have h1 : f i * (2^64 / d + 1) ≤ f i * (2^64 + 1) := Nat.mul_le_mul_left _ hmle
    have h2 : f i * (2^64 + 1) < 2^32 * (2^64 + 1) :=
      Nat.mul_lt_mul_of_pos_right (hf i hi) (by omega)
    have h3 : (2:ℕ)^32 * (2^64 + 1) < 2^104 := by norm_num
    have h4 : (2:ℕ)^104 ≤ 2^C := Nat.pow_le_pow_right (by decide) hC
    omega
  unfold barrett
  rw [Nat.one_shiftLeft, pack_scale]
  change slice C n 64 40 _ = _
  rw [slice_eq wp 64 40 _ fit (by omega)]
  apply pack_congr
  intro i hi
  have hsmall : f i * d < 2^64 := by
    have h1 : f i * d ≤ f i * 2^32 := Nat.mul_le_mul_left _ hd32.le
    have h2 : f i * 2^32 < 2^32 * 2^32 := Nat.mul_lt_mul_of_pos_right (hf i hi) (Nat.two_pow_pos 32)
    have h3 : (2:ℕ)^32 * 2^32 = 2^64 := by rw [← pow_add]
    omega
  have hdiv := magic_div (x := f i) hd (Nat.two_pow_pos 64) hm1 hm2 hsmall
  have hlt : f i / d < 2^40 := by
    have := Nat.div_le_self (f i) d
    have h40 : (2:ℕ)^32 < 2^40 := by norm_num
    have := hf i hi
    omega
  rw [Nat.shiftRight_eq_div_pow, hdiv, nmod_of_lt hlt]
theorem laneMin_eq {C n cap : ℕ} (hC : 62 ≤ C) (hcap : cap < 2^59) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2^59) :
    laneMin C n (packed C n f) cap = packed C n (fun i => min (f i) cap) := by
  have wp : 0 < C := by omega
  have p61 : (2:ℕ)^61 ≤ 2^C := Nat.pow_le_pow_right (by decide) (by omega)
  have p6061 : (2:ℕ)^60 + 2^59 < 2^61 := by norm_num
  have p5960 : (2:ℕ)^59 < 2^60 := by norm_num
  have hle : ∀ i < n, cap ≤ f i + 2^60 := fun i hi => by have := hf i hi; omega
  have ht : packed C n f + (ones C n <<< 60) - ones C n * cap =
      packed C n (fun i => f i + 2^60 - cap) := by
    rw [Nat.shiftLeft_eq, constant_eq _ _ _ wp, constant_eq _ _ _ wp, pack_add,
      pack_sub _ _ _ _ hle]
  have tfit : Fits C n (fun i => f i + 2^60 - cap) := fun i hi => by
    have := hf i hi
    show f i + 2^60 - cap < 2^C
    omega
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun i => if cap ≤ f i then 1 else 0 := ⟨_, rfl⟩
  have hge : (packed C n (fun i => f i + 2^60 - cap) >>> 60) &&& ones C n = packed C n g := by
    rw [slice_bit wp 60 (by omega) _ tfit, hg]
    apply pack_congr
    intro i hi
    have hfi := hf i hi
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hc : cap ≤ f i
    · have e : (f i + 2^60 - cap) / 2^60 = 1 := by
        apply Nat.div_eq_of_lt_le
        · omega
        · omega
      rw [e, show Nat.mod 1 2 = 1 from rfl, if_pos hc]
    · have e : (f i + 2^60 - cap) / 2^60 = 0 := Nat.div_eq_of_lt (by omega)
      rw [e, show Nat.mod 0 2 = 0 from rfl, if_neg hc]
  have pC : 0 < 2^C := Nat.two_pow_pos C
  have gfit : Fits C n (fun i => g i * (2^60 - 1)) := by
    intro i _
    show g i * (2^60 - 1) < 2^C
    have hg1 : g i ≤ 1 := by
      rw [hg]
      dsimp only
      split
      · exact le_refl 1
      · exact Nat.zero_le 1
    have h60 : 2^60 - 1 < 2^61 :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos 60) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) (by decide))
    calc g i * (2^60 - 1) ≤ 1 * (2^60 - 1) := Nat.mul_le_mul_right _ hg1
      _ = 2^60 - 1 := Nat.one_mul _
      _ < 2^61 := h60
      _ ≤ 2^C := p61
  have hsel : packed C n (fun i => f i + 2^60 - cap) &&& (packed C n g * lowMask 60) =
      packed C n (fun i => if cap ≤ f i then f i - cap else 0) := by
    rw [lowMask_eq, pack_scale, word_and wp _ _ tfit gfit]
    apply pack_congr
    intro i hi
    have hfi := hf i hi
    by_cases hc : cap ≤ f i
    · have hgi : g i = 1 := by rw [hg]; exact if_pos hc
      rw [hgi, one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_sub_mod (show 2^60 ≤ f i + 2^60 - cap by omega),
        Nat.mod_eq_of_lt (show f i + 2^60 - cap - 2^60 < 2^60 by omega), if_pos hc]
      omega
    · have hgi : g i = 0 := by rw [hg]; exact if_neg hc
      rw [hgi, zero_mul, Nat.and_zero, if_neg hc]
  have hle2 : ∀ i < n, (if cap ≤ f i then f i - cap else 0) ≤ f i := fun i _ => by
    split <;> omega
  simp only [laneMin]
  rw [ht, hge, hsel, pack_sub _ _ _ _ hle2]
  apply pack_congr
  intro i _
  split <;> omega
theorem and_le_one {b o : ℕ} (hb : b < 2) (ho : o ≤ 1) : b &&& o = (if o = 1 then b else 0) := by
  rcases (show o = 0 ∨ o = 1 by omega) with h | h
  · subst h; simp
  · subst h
    rw [if_pos rfl, Nat.and_one_is_mod]
    exact Nat.mod_eq_of_lt hb
theorem reach_eq {p n : ℕ} (hp : 0 < p) (o a : ℕ → ℕ) (ho : ∀ i < n, o i ≤ 1) (af : Fits p n a)
    (k : ℕ) (hk : k ≤ p) (f : ℕ → ℕ) (ff : Fits p n f)
    (fit : ∀ i < n, o i = 1 → f i * 2^(Nat.mod (a i) (2^k)) < 2^p) :
    reach p (packed p n o) (packed p n a) k (packed p n f) =
      packed p n (fun i => if o i = 1 then f i * 2^(Nat.mod (a i) (2^k)) else f i) := by
  have one_lt : 1 < 2^p := Nat.one_lt_two_pow_iff.mpr hp.ne'
  have hpow : 0 < 2^p := Nat.two_pow_pos p
  have ofit : Fits p n o := fun i hi => lt_of_le_of_lt (ho i hi) one_lt
  have hones : packed p n o = ones p n &&& packed p n o := by
    rw [ones_eq p n hp, word_and hp _ _ (fun i _ => one_lt) ofit]
    apply pack_congr
    intro i hi
    rw [and_le_one (by decide : 1 < 2) (ho i hi)]
    rcases (show o i = 0 ∨ o i = 1 by have := ho i hi; omega) with h | h <;> simp [h]
  induction k generalizing f with
  | zero =>
    simp only [reach]
    apply pack_congr
    intro i _
    have h1 : Nat.mod (a i) (2^0) = 0 := by rw [pow_zero]; exact Nat.mod_one _
    split
    · rw [h1, pow_zero, Nat.mul_one]
    · rfl
  | succ k ih =>
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => Nat.mod (a i >>> k) 2 := ⟨_, rfl⟩
    have sb (i : ℕ) : b i < 2 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    have bfit : Fits p n b := fun i _ => lt_of_lt_of_le (sb i) (by omega)
    obtain ⟨c, hcd⟩ : ∃ c : ℕ → ℕ, c = fun i => if o i = 1 then b i else 0 := ⟨_, rfl⟩
    have sc (i : ℕ) : c i = 0 ∨ c i = 1 := by
      rw [hcd]
      dsimp only
      split
      · have := sb i; omega
      · left; rfl
    have hbit : (packed p n a >>> k) &&& packed p n o = packed p n c := by
      rw [hones, ← Nat.land_assoc, slice_bit hp k (by omega) _ af, ← hb, word_and hp _ _ bfit ofit, hcd]
      apply pack_congr
      intro i hi
      exact and_le_one (sb i) (ho i hi)
    obtain ⟨g, hgd⟩ : ∃ g : ℕ → ℕ, g = fun i => if c i = 1 then f i else 0 := ⟨_, rfl⟩
    have mfit : Fits p n (fun i => c i * (2^p - 1)) := by
      intro i _
      show c i * (2^p - 1) < 2^p
      rcases sc i with h | h <;> rw [h] <;> omega
    have hmov : packed p n f &&& (packed p n c * lowMask p) = packed p n g := by
      rw [lowMask_eq, pack_scale, word_and hp _ _ ff mfit, hgd]
      apply pack_congr
      intro i hi
      rcases sc i with h | h
      · rw [h, zero_mul, Nat.and_zero, if_neg Nat.zero_ne_one]
      · rw [h, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ff i hi), if_pos rfl]
    have g_le (i : ℕ) (_ : i < n) : g i ≤ f i := by
      rw [hgd]; dsimp only; split <;> omega
    obtain ⟨mv, hmv⟩ : ∃ mv : ℕ → ℕ, mv = fun i => f i - g i + g i * 2^(2^k) := ⟨_, rfl⟩
    have transform (i : ℕ) (h1 : o i = 1) :
        mv i * 2^(Nat.mod (a i) (2^k)) = f i * 2^(Nat.mod (a i) (2^(k+1))) := by
      have hci : c i = b i := by rw [hcd]; exact if_pos h1
      have hbi : Nat.mod (a i >>> k) 2 = b i := by rw [hb]
      rw [digit_split, hbi, hmv]
      dsimp only
      rcases (show b i = 0 ∨ b i = 1 by have := sb i; omega) with z | z
      · have hg0 : g i = 0 := by rw [hgd]; dsimp only; rw [hci, z, if_neg Nat.zero_ne_one]
        rw [hg0, z]
        simp
      · have hg1 : g i = f i := by rw [hgd]; dsimp only; rw [hci, z, if_pos rfl]
        rw [hg1, z, Nat.sub_self, Nat.zero_add, Nat.mul_one, pow_add]
        ring
    have keep (i : ℕ) (h0 : ¬ o i = 1) : mv i = f i := by
      have hci : c i = 0 := by rw [hcd]; exact if_neg h0
      have hg0 : g i = 0 := by rw [hgd]; dsimp only; rw [hci, if_neg Nat.zero_ne_one]
      rw [hmv]
      dsimp only
      rw [hg0]
      simp
    have mvfit : Fits p n mv := by
      intro i hi
      by_cases h1 : o i = 1
      · have e := transform i h1
        have hpos : 0 < 2^(Nat.mod (a i) (2^k)) := Nat.two_pow_pos _
        have hle : mv i ≤ mv i * 2^(Nat.mod (a i) (2^k)) := Nat.le_mul_of_pos_right _ hpos
        rw [e] at hle
        exact lt_of_le_of_lt hle (fit i hi h1)
      · rw [keep i h1]; exact ff i hi
    simp only [reach, strict_eq]
    rw [hbit, hmov, pack_sub _ _ _ _ g_le, Nat.one_shiftLeft, Nat.shiftLeft_eq, pack_scale, pack_add,
      ← hmv]
    rw [ih (by omega) mv mvfit (fun i hi h1 => by rw [transform i h1]; exact fit i hi h1)]
    apply pack_congr
    intro i _
    by_cases h1 : o i = 1
    · rw [if_pos h1, if_pos h1]; exact transform i h1
    · rw [if_neg h1, if_neg h1]; exact keep i h1
def bunch (w k : ℕ) (f : ℕ→ℕ) (j : ℕ) := packed w (2^k) (fun i => f (2^k*j+i))
theorem bunch_pair (w k : ℕ) (f : ℕ→ℕ) (j : ℕ) :
    bunch w (k+1) f j=bunch w k f (2*j)+bunch w k f (2*j+1)*2^(w*2^k) := by
  let n := 2^k
  have du : 2^(k+1)=n+n := by dsimp [n]; rw [pow_succ,Nat.mul_two]
  have l (i : ℕ) : (n+n)*j+i=n*(2*j)+i := by ring
  have h (i : ℕ) : (n+n)*j+(n+i)=n*(2*j+1)+i := by ring
  rw [bunch,du]
  have sp := word_split (2^w) n n (fun i => f ((n+n)*j+i))
  change word (2^w) (n+n) (fun i => f ((n+n)*j+i)) = _
  rw [sp,pow_mul,Nat.mul_comm _ ((2^w)^(2^k))]
  simp only [h]
  simp only [l]; rfl
theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    x+y*2^w < 2^(2*w) := by
  have he : 2^h ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul,pow_add]; omega
theorem pairs (w m : ℕ) (f : ℕ → ℕ) : packed w (2*m) f =
    packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^w) := by
  induction m with
  | zero => simp [packed,word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed,word,Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2^w)^(2*m) = (2^(2*w))^m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ,sq]; ring
theorem raise_eq {w p k r : ℕ} (wp : 0<w) (le : w≤p) (f : ℕ→ℕ)
    (fit : Fits w (2^(r+(k+1))) f) :
    (packed (p*2^(k+1)) (2^r) (bunch w (k+1) f) &&&
        pattern ((1 <<< (k+1)) * p) (lowMask ((1 <<< k) * w)) r) +
      ((packed (p*2^(k+1)) (2^r) (bunch w (k+1) f) -
        (packed (p*2^(k+1)) (2^r) (bunch w (k+1) f) &&&
          pattern ((1 <<< (k+1)) * p) (lowMask ((1 <<< k) * w)) r)) <<< ((1 <<< k) * (p - w))) =
      packed (p*2^k) (2^(r+1)) (bunch w k f) := by
  let m := 2^k
  let n := 2^r
  let W := w*m
  let P := p*m
  have hw : W≤P := Nat.mul_le_mul_right m le
  have hp : 0<P := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have size : 2^(r+(k+1))=m*(2*n) := by dsimp [m,n]; rw [pow_add,pow_succ]; ring
  have fitB (j : ℕ) (hj : j<2*n) : bunch w k f j < 2^W := by
    apply packed_lt
    intro i hi
    apply fit
    rw [size]
    have z := Nat.mul_le_mul_left m (show j+1≤2*n by omega)
    rw [Nat.mul_succ] at z
    change m*j+i < m*(2*n)
    change i < m at hi
    omega
  let a := fun j => bunch w k f (2*j)
  let b := fun j => bunch w k f (2*j+1)
  let v := fun j => a j+b j*2^W
  have af (i : ℕ) (hi : i<n) : a i<2^W := fitB _ (by omega)
  have bf (i : ℕ) (hi : i<n) : b i<2^W := fitB _ (by omega)
  have cap : Fits (2*P) n v := by
    intro i hi
    exact (pair_bound (le_refl W) (af i hi) (bf i hi)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 2*W≤2*P))
  have orig : packed (p*2^(k+1)) n (bunch w (k+1) f)=packed (2*P) n v := by
    rw [show p*2^(k+1)=2*P by dsimp [P,m]; rw [pow_succ]; ring]
    exact pack_congr _ _ fun i _ => bunch_pair _ _ _ _
  have msk : pattern ((1 <<< (k+1)) * p) (lowMask ((1 <<< k) * w)) r = mask (2*P) n W := by
    rw [pattern_eq, mask_eq (2*P) n W (by omega), lowMask_eq, Nat.one_shiftLeft, Nat.one_shiftLeft]
    have sz : 2^(k+1)*p=2*P := by dsimp [P,m]; rw [pow_succ]; ring
    have sw : 2^k*w = W := by dsimp [W,m]; ring
    rw [sz, sw]
  have low : packed (2*P) n v &&& mask (2*P) n W=packed (2*P) n a := by
    change slice (2*P) n 0 W (packed (2*P) n v)=_
    rw [slice_eq (by omega) 0 W v cap (by omega)]
    apply pack_congr
    intro i hi
    dsimp only [v,Nat.shiftRight_zero]
    rw [nmod_add_mul_right,nmod_of_lt (af i hi)]
  have sub : packed (2*P) n v-packed (2*P) n a=packed (2*P) n (fun j => b j*2^W) := by
    rw [pack_sub _ _ _ _ (fun j _ => Nat.le_add_right _ _)]
    apply pack_congr
    intro i _; simp only [v, Nat.add_sub_cancel_left]
  have expo : W+(1 <<< k)*(p-w)=P := by
    dsimp [W,P,m]; rw [Nat.one_shiftLeft, Nat.mul_comm (2^k) (p-w), ← Nat.add_mul, Nat.add_sub_of_le le]
  have out : 2^(r+1)=2*n := by dsimp [n]; rw [pow_succ']
  change (packed (p*2^(k+1)) n (bunch w (k+1) f) &&& _) + ((packed (p*2^(k+1)) n (bunch w (k+1) f) -
    (packed (p*2^(k+1)) n (bunch w (k+1) f) &&& _)) <<< _) = _
  rw [orig,msk,low,sub,Nat.shiftLeft_eq,pack_scale,pack_add,out,pairs P n]
  apply pack_congr
  intro i _
  change a i+(b i*2^W)*2^((1 <<< k)*(p-w))=a i+b i*2^P
  rw [Nat.mul_assoc,← pow_add,expo]
theorem spreadRows_eq {n Q : ℕ} (np : 0<n) (le : n≤Q) (lv : ℕ) (f : ℕ→ℕ) (fit : Fits n (2^lv) f) :
    spreadRows n Q lv lv (packed n (2^lv) f) = packed Q (2^lv) f := by
  have go (k r : ℕ) (size : lv=r+k) :
      spreadRows n Q lv k (packed (Q*2^k) (2^r) (bunch n k f))=packed Q (2^lv) f := by
    induction k generalizing r with
    | zero =>
      have h : lv=r := by omega
      subst h
      simp only [spreadRows,pow_zero,Nat.mul_one,bunch,packed,word,Finset.sum_range_one,
        Nat.one_mul,Nat.add_zero,mul_one]
    | succ k ih =>
      have eqn : lv-k-1=r := by omega
      simp only [spreadRows, strict_eq]
      rw [eqn, raise_eq np le f (size ▸ fit)]
      exact ih (r+1) (by omega)
  have eqn := go lv 0 (by omega)
  simpa only [pow_zero,bunch,packed,word,Finset.sum_range_one,Nat.mul_zero,Nat.zero_add,mul_one]
    using eqn
theorem aligned_iff {r u : ℕ} (hr : r / 2 * 2 + 1 = r) : r ∣ 2*u+1 ↔ Nat.mod u r = (r-1)/2 := by
  have rpos : 0 < r := by omega
  have hdm := nmod_add_div u r
  have hlt := nmod_lt u rpos
  obtain ⟨v, hv⟩ : ∃ v, v = Nat.mod u r := ⟨_, rfl⟩
  rw [← hv] at hdm hlt ⊢
  have e : 2*u+1 = r*(2*(u/r)) + (2*v+1) := by
    have h2 : 2*u = 2*v + 2*(r*(u/r)) := by omega
    rw [h2]; ring
  have key : r ∣ 2*u+1 ↔ r ∣ 2*v+1 := by
    rw [e]
    exact Nat.dvd_add_right (Dvd.intro _ rfl)
  rw [key]
  constructor
  · rintro ⟨t, ht⟩
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · rcases (show t = 0 ∨ t = 1 by omega) with h | h
      · subst h; omega
      · subst h; omega
    · have := Nat.mul_le_mul_left r h2
      omega
  · intro h
    exact ⟨1, by omega⟩
def kap (p A : ℕ) : ℕ := Nat.mod (p - Nat.mod (A * ((p + 1) / 2)) p) p
def dlt (p : ℕ) : ℕ := Nat.mod (p - Nat.mod ((p + 1) / 2) p) p
theorem phase_iff {p A beta u : ℕ} (hp : p / 2 * 2 + 1 = p) :
    p ∣ A*beta + 2*u + 1 ↔ Nat.mod u p = Nat.mod (beta * kap p A + dlt p) p := by
  have ppos : 0 < p := by omega
  obtain ⟨I, hI⟩ : ∃ I, I = (p + 1) / 2 := ⟨_, rfl⟩
  have h2I : 2 * I = p + 1 := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = Nat.mod (A * I) p := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Nat.mod I p := ⟨_, rfl⟩
  have hK : kap p A = Nat.mod (p - X) p := by rw [hX, hI]; rfl
  have hD : dlt p = Nat.mod (p - Y) p := by rw [hY, hI]; rfl
  obtain ⟨K, hK'⟩ : ∃ K, K = kap p A := ⟨_, rfl⟩
  obtain ⟨D, hD'⟩ : ∃ D, D = dlt p := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.mod (beta * K + D) p := ⟨_, rfl⟩
  rw [← hK', ← hD', ← ht]
  have hXl : X < p := by rw [hX]; exact nmod_lt _ ppos
  have hYl : Y < p := by rw [hY]; exact nmod_lt _ ppos
  have htl : t < p := by rw [ht]; exact nmod_lt _ ppos
  obtain ⟨q1, hq1⟩ : ∃ q, q = A * I / p := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, q = I / p := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ q, q = (p - X) / p := ⟨_, rfl⟩
  obtain ⟨q4, hq4⟩ : ∃ q, q = (p - Y) / p := ⟨_, rfl⟩
  obtain ⟨q5, hq5⟩ : ∃ q, q = (beta * K + D) / p := ⟨_, rfl⟩
  have eX : X + p * q1 = A * I := by rw [hX, hq1]; exact nmod_add_div _ _
  have eY : Y + p * q2 = I := by rw [hY, hq2]; exact nmod_add_div _ _
  have eK : K + p * q3 + X = p := by
    have := nmod_add_div (p - X) p
    rw [← hK, ← hK', ← hq3] at this
    omega
  have eD : D + p * q4 + Y = p := by
    have := nmod_add_div (p - Y) p
    rw [← hD, ← hD', ← hq4] at this
    omega
  have eT : t + p * q5 = beta * K + D := by rw [ht, hq5]; exact nmod_add_div _ _
  have cX : (X:ℤ) + p * q1 = A * I := by exact_mod_cast eX
  have cY : (Y:ℤ) + p * q2 = I := by exact_mod_cast eY
  have cK : (K:ℤ) + p * q3 + X = p := by exact_mod_cast eK
  have cD : (D:ℤ) + p * q4 + Y = p := by exact_mod_cast eD
  have cT : (t:ℤ) + p * q5 = beta * K + D := by exact_mod_cast eT
  have cI : (2:ℤ) * I = p + 1 := by exact_mod_cast h2I
  have key : (p:ℤ) ∣ (A:ℤ)*beta + 2*t + 1 := by
    refine ⟨2*beta - A*beta + 2*beta*q1 - 2*beta*q3 + 1 + 2*q2 - 2*q4 - 2*q5, ?_⟩
    linear_combination 2*cT + 2*(beta:ℤ)*cK + 2*cD - 2*(beta:ℤ)*cX - 2*cY - ((A:ℤ)*beta + 1)*cI
  have odd_cancel : ∀ z : ℤ, (p:ℤ) ∣ 2*z → (p:ℤ) ∣ z := by
    intro z hz
    have e : z = I * (2*z) - p * z := by linear_combination (-z) * cI
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (Dvd.intro _ rfl)
  constructor
  · intro hd
    have hd' : (p:ℤ) ∣ (A:ℤ)*beta + 2*u + 1 := by exact_mod_cast hd
    have hdiff : (p:ℤ) ∣ 2*((u:ℤ) - t) := by
      have h0 := dvd_sub hd' key
      have e : (A:ℤ)*beta + 2*u + 1 - ((A:ℤ)*beta + 2*t + 1) = 2*((u:ℤ) - t) := by ring
      rwa [e] at h0
    have hu := odd_cancel _ hdiff
    have hnat : p ∣ u + p - t := by
      have h1 : (p:ℤ) ∣ ((u + p - t : ℕ) : ℤ) := by
        have e : ((u + p - t : ℕ) : ℤ) = ((u:ℤ) - t) + p * 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [e]
        exact dvd_add hu (Dvd.intro _ rfl)
      exact_mod_cast h1
    obtain ⟨k, hk⟩ := hnat
    have hu2 : u + p = t + p * k := by omega
    have h3 := nmod_add_mul t p k
    rw [← hu2, nmod_of_lt htl] at h3
    have h4 : Nat.mod (u + p) p = Nat.mod u p := by
      have h5 := nmod_add_mul u p 1
      rwa [Nat.mul_one] at h5
    rw [← h4, h3]
  · intro hm
    obtain ⟨q, hq⟩ : ∃ q, q = u / p := ⟨_, rfl⟩
    have hu : t + p * q = u := by rw [← hm, hq]; exact nmod_add_div u p
    have keyN : p ∣ A*beta + 2*t + 1 := by exact_mod_cast key
    have e : A*beta + 2*u + 1 = (A*beta + 2*t + 1) + p*(2*q) := by rw [← hu]; ring
    rw [e]
    exact Nat.dvd_add keyN (Dvd.intro _ rfl)
theorem bit_add_pow {x k : ℕ} (h : x.testBit k = false) (i : ℕ) :
    (x + 2^k).testBit i = (x.testBit i || decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + Nat.mod x (2^(k+1)) = x := Nat.div_add_mod x _
  have hr1 : Nat.mod x (2^(k+1)) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (Nat.mod x (2^(k+1))).testBit k = false := by
    rw [bit_mod]; simp [h]
  have hr : Nat.mod x (2^(k+1)) < 2^k := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hr1
    rw [hrk] at this; exact Bool.false_ne_true this
  have hs : 2^k + Nat.mod x (2^(k+1)) < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x + 2^k = 2^(k+1) * (x / 2^(k+1)) + (2^k + Nat.mod x (2^(k+1))) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs]
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, ite_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_two_pow_add_eq, hrk]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, ite_false]
    simp [show i ≠ k by omega]
theorem bit_sub_pow {x k : ℕ} (h : x.testBit k = true) (i : ℕ) :
    (x - 2^k).testBit i = (x.testBit i && !decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + Nat.mod x (2^(k+1)) = x := Nat.div_add_mod x _
  have hr1 : Nat.mod x (2^(k+1)) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (Nat.mod x (2^(k+1))).testBit k = true := by
    rw [bit_mod]; simp [h]
  have hr : 2^k ≤ Nat.mod x (2^(k+1)) := Nat.ge_two_pow_of_testBit hrk
  have hs : Nat.mod x (2^(k+1)) - 2^k < 2^k := by have e := pow_succ 2 k; omega
  have hs' : Nat.mod x (2^(k+1)) - 2^k < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x - 2^k = 2^(k+1) * (x / 2^(k+1)) + (Nat.mod x (2^(k+1)) - 2^k) := by omega
  have er : Nat.mod x (2^(k+1)) = 2^k + (Nat.mod x (2^(k+1)) - 2^k) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs']
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, ite_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_lt_two_pow hs]; simp
    · rw [er, Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, ite_false]
    simp [show i ≠ k by omega]
theorem bit_mod_iff (j k : ℕ) : j.testBit k = decide (2^k ≤ Nat.mod j (2^(k+1))) := by
  have hm : (Nat.mod j (2^(k+1))).testBit k = j.testBit k := by
    rw [bit_mod]; simp
  rw [← hm]
  by_cases h : 2^k ≤ Nat.mod j (2^(k+1))
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]; simp [h]
theorem bit_borrow {j c : ℕ} (hc : j.testBit c = false) (hj : 2^c ≤ j) :
    (j - 2^c).testBit (c+1) = !j.testBit (c+1) := by
  have hdm := nmod_add_div j (2^(c+1))
  have hrl : Nat.mod j (2^(c+1)) < 2^(c+1) := nmod_lt _ (Nat.two_pow_pos _)
  have hrc : Nat.mod j (2^(c+1)) < 2^c := by
    have := bit_mod_iff j c
    rw [hc] at this
    by_contra hh
    have hh' : 2^c ≤ Nat.mod j (2^(c+1)) := Nat.le_of_not_lt hh
    rw [decide_eq_true hh'] at this
    exact Bool.false_ne_true this
  have e2 : 2^(c+1) = 2^c + 2^c := by rw [pow_succ, Nat.mul_two]
  have hH : 1 ≤ j / 2^(c+1) := by
    by_contra hh
    have h0 : j / 2^(c+1) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hh)
    rw [h0, Nat.mul_zero, Nat.add_zero] at hdm
    omega
  obtain ⟨H, hH'⟩ : ∃ H, j / 2^(c+1) = H + 1 := ⟨j / 2^(c+1) - 1, by omega⟩
  rw [hH', Nat.mul_succ] at hdm
  have hj1 : j = 2^(c+1) * (H + 1) + Nat.mod j (2^(c+1)) := by rw [Nat.mul_succ]; omega
  have hj2 : j - 2^c = 2^(c+1) * H + (2^c + Nat.mod j (2^(c+1))) := by omega
  have hb2 : 2^c + Nat.mod j (2^(c+1)) < 2^(c+1) := by omega
  rw [hj2, Nat.testBit_two_pow_mul_add _ hb2]
  conv_rhs => rw [hj1, Nat.testBit_two_pow_mul_add _ hrl]
  simp only [Nat.lt_irrefl, if_false, Nat.sub_self]
  rw [show H + 1 = 2^0 + H by rw [pow_zero, Nat.add_comm], Nat.testBit_two_pow_add_eq, Bool.not_not]
theorem half_iff (M N j : ℕ) (hMN : M + 1 = N) :
    decide (j < 2^M) = (decide (j < 2^N) && !j.testBit M) := by
  subst hMN
  have e : 2^(M+1) = 2^M + 2^M := by rw [pow_succ, Nat.mul_two]
  by_cases h : j < 2^M
  · have h1 : j < 2^(M+1) := by omega
    simp [h, h1, Nat.testBit_lt_two_pow h]
  · by_cases h1 : j < 2^(M+1)
    · have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt h) h1
      simp [h, h1, hb]
    · simp [h, h1]
theorem zm_step {N c j : ℕ} (hcN : c + 1 < N) :
    ((decide (j < 2^N) && !j.testBit (c+1)) ^^
      (decide (j ≥ 2^c) && (decide (j - 2^c < 2^N) && !(j - 2^c).testBit (c+1)))) =
    (decide (j < 2^N) && !j.testBit c) := by
  have pcN : 2^c < 2^N := Nat.pow_lt_pow_right (by decide) (by omega)
  have pc1N : 2^(c+1) ≤ 2^N := Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : 2^(c+1) = 2^c + 2^c := by rw [pow_succ, Nat.mul_two]
  by_cases hb : j.testBit c = true
  · have hj : 2^c ≤ j := Nat.ge_two_pow_of_testBit hb
    have e1 : (j - 2^c).testBit (c+1) = j.testBit (c+1) := by rw [bit_sub_pow hb]; simp
    have e3 : (j - 2^c < 2^N) ↔ (j < 2^N) := by
      constructor
      · intro h
        by_contra hh
        have hge : 2^N ≤ j := Nat.le_of_not_lt hh
        have hlow := nmod_add_div j (2^N)
        have hlowb : (Nat.mod j (2^N)).testBit c = true := by rw [bit_mod]; simp [hb, show c < N by omega]
        have hlowge : 2^c ≤ Nat.mod j (2^N) := Nat.ge_two_pow_of_testBit hlowb
        have hq : 0 < j / 2^N := Nat.div_pos hge (Nat.two_pow_pos N)
        have hq2 : 2^N ≤ 2^N * (j / 2^N) := Nat.le_mul_of_pos_right _ hq
        omega
      · intro h; exact lt_of_le_of_lt (Nat.sub_le _ _) h
    rw [e1, hb]
    generalize j.testBit (c+1) = bb
    by_cases hN : j < 2^N
    · have h1 : j - 2^c < 2^N := e3.mpr hN
      simp [hN, h1, hj]
    · have h1 : ¬ j - 2^c < 2^N := fun h => hN (e3.mp h)
      simp [hN, h1, hj]
  · have hb' : j.testBit c = false := by simpa using hb
    rw [hb']
    by_cases hj : 2^c ≤ j
    · rw [bit_borrow hb' hj]
      by_cases hN : j < 2^N
      · have h1 : j - 2^c < 2^N := lt_of_le_of_lt (Nat.sub_le _ _) hN
        simp only [ge_iff_le, decide_eq_true hj, decide_eq_true hN, decide_eq_true h1, Bool.true_and,
          Bool.not_not, Bool.not_false, Bool.and_true]
        cases j.testBit (c+1) <;> rfl
      · have hfalse : (decide (j - 2^c < 2^N) && j.testBit (c+1)) = false := by
          by_cases h1 : j - 2^c < 2^N
          · have hlt : j - 2^N < 2^c := by omega
            have hjN : j = 2^N + (j - 2^N) := by omega
            have hb1 : j.testBit (c+1) = false := by
              rw [hjN, Nat.testBit_two_pow_add_gt (by omega)]
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
            rw [hb1]; simp
          · simp [h1]
        simp only [ge_iff_le, decide_eq_true hj, decide_eq_false hN, Bool.false_and, Bool.true_and,
          Bool.not_not, Bool.false_xor, Bool.not_false, Bool.and_true]
        exact hfalse
    · have hjc : j < 2^c := Nat.lt_of_not_le hj
      have hb1 : j.testBit (c+1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hjc (Nat.pow_le_pow_right (by decide) (by omega)))
      have hN : j < 2^N := by omega
      simp [hj, hb1, hN]
theorem zeroMask_bit (N : ℕ) : ∀ t, t + 1 ≤ N → ∀ j,
    (zeroMask N t).testBit j = (decide (j < 2^N) && !j.testBit (N-1-t)) := by
  intro t
  induction t with
  | zero =>
    intro hN j
    simp only [zeroMask]
    rw [lowMask_eq, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.sub_zero]
    exact half_iff (N - 1) N j (by omega)
  | succ t ih =>
    intro hN j
    have hc : N - 2 - t + 1 = N - 1 - t := by omega
    have hc' : N - 1 - (t + 1) = N - 2 - t := by omega
    simp only [zeroMask, strict_eq]
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.one_shiftLeft, ih (by omega) j,
      ih (by omega) (j - 2^(N-2-t)), hc', ← hc]
    exact zm_step (by omega)
theorem zeroMask_lt (N t : ℕ) (ht : t + 1 ≤ N) : zeroMask N t < 2^(2^N) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [zeroMask_bit N t ht i]
  simp [Nat.not_lt.mpr hi]
theorem swapMask_bit {N A B : ℕ} (hBA : B < A) (hA : A < N) (j : ℕ) :
    (swapMask N A B).testBit j = (decide (j < 2^N) && !j.testBit A && j.testBit B) := by
  have hzB := zeroMask_bit N (N - 1 - B) (by omega)
  have hzA := zeroMask_bit N (N - 1 - A) (by omega)
  have eB : N - 1 - (N - 1 - B) = B := by omega
  have eA : N - 1 - (N - 1 - A) = A := by omega
  have hlt := zeroMask_lt N (N - 1 - B) (by omega)
  unfold swapMask
  rw [lowMask_eq, Nat.one_shiftLeft, Nat.sub_sub, Nat.add_comm 1, Nat.testBit_and,
    Nat.testBit_two_pow_sub_succ hlt, hzB, hzA, eB, eA]
  generalize decide (j < 2^N) = a
  generalize j.testBit A = b
  generalize j.testBit B = c
  revert a b c
  decide
def tau (A B i : ℕ) : ℕ := if i = A then B else if i = B then A else i
def sw (A B j : ℕ) : ℕ :=
  if j.testBit A = j.testBit B then j else if j.testBit B then j + (2^A - 2^B) else j - (2^A - 2^B)
theorem add_shuffle (j a b : ℕ) (hb : b ≤ j) (hab : b ≤ a) : j + (a - b) = (j - b) + a := by omega
theorem sub_shuffle (j a b : ℕ) (hab : b ≤ a) (ha : a ≤ j) : j - (a - b) = (j - a) + b := by omega
theorem sw_bit {A B : ℕ} (hBA : B < A) (j i : ℕ) : (sw A B j).testBit i = j.testBit (tau A B i) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  unfold sw tau
  by_cases he : j.testBit A = j.testBit B
  · rw [if_pos he]
    by_cases hA : i = A
    · subst hA; simp [he]
    · by_cases hB : i = B
      · subst hB; simp [hA, he]
      · simp [hA, hB]
  · rw [if_neg he]
    by_cases hb : j.testBit B = true
    · have ha : j.testBit A = false := by
        cases h : j.testBit A <;> simp_all
      rw [if_pos hb]
      have le : 2^B ≤ j := Nat.ge_two_pow_of_testBit hb
      have ex : j + (2^A - 2^B) = (j - 2^B) + 2^A := add_shuffle j _ _ le p2.le
      have ha' : (j - 2^B).testBit A = false := by
        rw [bit_sub_pow hb]; simp [ha]
      rw [ex, bit_add_pow ha', bit_sub_pow hb]
      by_cases hA : i = A
      · subst hA; simp [hb, hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
    · have hb' : j.testBit B = false := by simpa using hb
      have ha : j.testBit A = true := by
        cases h : j.testBit A <;> simp_all
      rw [if_neg hb]
      have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit ha
      have ex : j - (2^A - 2^B) = (j - 2^A) + 2^B := sub_shuffle j _ _ p2.le le
      have hb2 : (j - 2^A).testBit B = false := by
        rw [bit_sub_pow ha]; simp [hb']
      rw [ex, bit_add_pow hb2, bit_sub_pow ha]
      by_cases hA : i = A
      · subst hA; simp [hb', hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
theorem sw_ne {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    sw A B k = k + (2^A - 2^B) := by
  unfold sw; simp [ha, hb]
theorem partner {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    (k + (2^A - 2^B)).testBit A = true ∧ (k + (2^A - 2^B)).testBit B = false := by
  have h1 := sw_bit hBA k A
  have h2 := sw_bit hBA k B
  rw [sw_ne hBA ha hb] at h1 h2
  simp only [tau, ite_true, hBA.ne, ite_false] at h1 h2
  exact ⟨h1.trans hb, h2.trans ha⟩
theorem dswap_bit {n A B x M : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n))
    (Mb : ∀ j, M.testBit j = (decide (j < 2^n) && !j.testBit A && j.testBit B)) (j : ℕ) :
    (dswap x (2^A - 2^B) M).testBit j = x.testBit (sw A B j) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  have xb : ∀ k, 2^n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have noPrev : ∀ k, 2^A - 2^B ≤ k → (k - (2^A - 2^B)).testBit A = false →
      (k - (2^A - 2^B)).testBit B = true → k.testBit A = true ∧ k.testBit B = false := by
    intro k hk ha hb
    have := partner hBA ha hb
    rwa [Nat.sub_add_cancel hk] at this
  simp only [dswap, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Mb]
  cases hjA : j.testBit A <;> cases hjB : j.testBit B
  ·
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]; simp
  ·
    rw [sw_ne hBA hjA hjB]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]
    rw [Nat.add_comm (2^A - 2^B) j]
    by_cases hj : j < 2^n
    · simp only [hj, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.xor_false]
      cases x.testBit j <;> simp
    · have h1 := xb j (Nat.le_of_not_lt hj)
      have h2 := xb (j + (2^A - 2^B)) ((Nat.le_of_not_lt hj).trans (Nat.le_add_right _ _))
      simp [hj, h1, h2]
  ·
    have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit hjA
    have hs : 2^A - 2^B ≤ j := (Nat.sub_le _ _).trans le
    have e : sw A B j = j - (2^A - 2^B) := by unfold sw; simp [hjA, hjB]
    have k1 := sw_bit hBA j A
    have k2 := sw_bit hBA j B
    rw [e] at k1 k2
    simp only [tau, ite_true, hBA.ne, ite_false, hjA, hjB] at k1 k2
    rw [e, Nat.add_sub_cancel' hs, k1, k2]
    by_cases hk : j - (2^A - 2^B) < 2^n
    · simp [hs, hk]
    · have h1 := xb j ((Nat.le_of_not_lt hk).trans (Nat.sub_le _ _))
      have h2 := xb (j - (2^A - 2^B)) (Nat.le_of_not_lt hk)
      simp [h1, h2]
  ·
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjB] at this; simp at this
      · simp [hs]
    rw [z]; simp
theorem sw_high {A B n : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) (hj : 2^n ≤ j) : 2^n ≤ sw A B j := by
  by_contra hc
  have small := Nat.lt_of_not_le hc
  have : j < 2^n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e := sw_bit hBA j i
    have t : tau A B i = i := by unfold tau; simp [show i ≠ A by omega, show i ≠ B by omega]
    rw [t] at e
    rw [← e]
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
  omega
theorem swap_spec {N A B x : ℕ} (hBA : B < A) (hA : A < N) (hx : x < 2^(2^N)) :
    dswap x ((1 <<< A) - (1 <<< B)) (swapMask N A B) < 2^(2^N) ∧
      ∀ j, (dswap x ((1 <<< A) - (1 <<< B)) (swapMask N A B)).testBit j = x.testBit (sw A B j) := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  have hb := dswap_bit hBA hA hx (swapMask_bit hBA hA)
  refine ⟨?_, hb⟩
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [hb]
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (sw_high hBA hA j hj)))
def idxPerm : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => j
  | p :: L, j => sw p.1 p.2 (idxPerm L j)
def rho : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: L, i => rho L (tau p.1 p.2 i)
def ValidL (n : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, p.2 < p.1 ∧ p.1 < n
theorem perm_spec (N : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL N L) (x : ℕ) (hx : x < 2^(2^N)) :
    perm N L x < 2^(2^N) ∧ ∀ j, (perm N L x).testBit j = x.testBit (idxPerm L j) := by
  induction L generalizing x with
  | nil => exact ⟨hx, fun j => rfl⟩
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL N L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨b1, b2⟩ := swap_spec (x := x) hp.1 hp.2 hx
    obtain ⟨c1, c2⟩ := ih hL' _ b1
    simp only [perm, strict_eq]
    refine ⟨c1, fun j => ?_⟩
    show _ = x.testBit (sw p.1 p.2 (idxPerm L j))
    rw [c2, b2]
theorem idxPerm_bit (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (j i : ℕ) :
    (idxPerm L j).testBit i = j.testBit (rho L i) := by
  induction L generalizing i with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [idxPerm, rho]
    rw [sw_bit hp.1, ih hL']
theorem rho_high (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (i : ℕ) (hi : n ≤ i) : rho L i = i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [rho]
    have t : tau p.1 p.2 i = i := by unfold tau; simp [show i ≠ p.1 by omega, show i ≠ p.2 by omega]
    rw [t, ih hL']
def bitLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x => if x = 0 then 0 else bitLen f (x >>> 1) + 1
theorem lt_two_pow_bitLen : ∀ (f x : ℕ), x < 2^f → x < 2^(bitLen f x) := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have hz : x = 0 := by simpa using hx
    subst hz
    exact Nat.two_pow_pos _
  | succ f ih =>
    intro x hx
    by_cases hz : x = 0
    · subst hz; exact Nat.two_pow_pos _
    · have hh : x / 2 < 2^f := by rw [pow_succ] at hx; omega
      have ih' := ih (x / 2) hh
      rw [bitLen, if_neg hz, Nat.shiftRight_eq_div_pow, pow_one, pow_succ]
      omega
theorem single_row (n r t : ℕ) (ht : t < r) :
    lowMask n <<< (t * n) = packed n r (fun v => if v = t then 2^n - 1 else 0) := by
  rw [lowMask_eq, Nat.shiftLeft_eq]
  simp only [packed, word]
  rw [Finset.sum_eq_single t]
  · rw [if_pos rfl, Nat.mul_comm t n, pow_mul]
  · intro v _ hv
    rw [if_neg hv, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr ht) h
theorem strike_aligned_rows (n r K : ℕ) (hr : r / 2 * 2 + 1 = r) :
    pattern (r * n) (lowMask n <<< (((r - 1) / 2) * n)) K =
      packed n (2^K * r) (fun u => if r ∣ 2*u+1 then 2^n - 1 else 0) := by
  have rpos : 0 < r := by omega
  rw [single_row n r ((r-1)/2) (by omega), Nat.mul_comm r n, pattern_rows n r K rpos]
  apply pack_congr
  intro u _
  have e := aligned_iff (u := u) hr
  by_cases h : r ∣ 2*u+1
  · rw [if_pos h, if_pos (e.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (e.mpr h'))]
end CutSound.Swar
end
section
namespace CutSound.Swar
open CutSound.Word CutSound.SwarWord
theorem add_two_pow_eq_or {x k : ℕ} (h : x.testBit k = false) : x + 2^k = x ||| 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_add_pow h, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi, Ne.symm hi]
theorem add_eq_or_of_and_eq_zero : ∀ (b a : ℕ), a &&& b = 0 → a + b = a ||| b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hab
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · have hb0 : b ≠ 0 := by omega
      obtain ⟨k, hk⟩ : ∃ k, k = Nat.log2 b := ⟨_, rfl⟩
      have h1 : 2^k ≤ b := by rw [hk]; exact Nat.log2_self_le hb0
      have h2 : b < 2^(k+1) := by rw [hk]; exact Nat.lt_log2_self
      have hbk : b.testBit k = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
      have hab' (i : ℕ) : (a.testBit i && b.testBit i) = false := by
        have := congrArg (fun z => z.testBit i) hab
        simpa only [Nat.testBit_and, Nat.zero_testBit] using this
      have hak : a.testBit k = false := by
        have := hab' k
        rw [hbk, Bool.and_true] at this
        exact this
      have hb' : b - 2^k < b := by have := Nat.two_pow_pos k; omega
      have hsub : a &&& (b - 2^k) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, bit_sub_pow hbk, Nat.zero_testBit, ← Bool.and_assoc, hab' i,
          Bool.false_and]
      have e1 := ih (b - 2^k) hb' a hsub
      have hbit1 : (b - 2^k).testBit k = false := by rw [bit_sub_pow hbk]; simp
      have hbit : (a ||| (b - 2^k)).testBit k = false := by
        simp [Nat.testBit_or, hak, hbit1]
      have e2 : b = (b - 2^k) + 2^k := by omega
      calc a + b = (a + (b - 2^k)) + 2^k := by omega
        _ = (a ||| (b - 2^k)) + 2^k := by rw [e1]
        _ = (a ||| (b - 2^k)) ||| 2^k := add_two_pow_eq_or hbit
        _ = a ||| ((b - 2^k) ||| 2^k) := Nat.or_assoc _ _ _
        _ = a ||| b := by rw [← add_two_pow_eq_or hbit1, ← e2]
theorem sub_and_eq_xor (x M : ℕ) : x - (x &&& M) = x ^^^ (x &&& M) := by
  have h1 : (x ^^^ (x &&& M)) &&& (x &&& M) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases x.testBit i <;> cases M.testBit i <;> rfl
  have h2 : (x ^^^ (x &&& M)) ||| (x &&& M) = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases x.testBit i <;> cases M.testBit i <;> rfl
  have h3 := add_eq_or_of_and_eq_zero _ _ h1
  rw [h2] at h3
  omega
def expandStep (x M d : ℕ) : ℕ := (x ^^^ (x &&& M)) ||| ((x &&& M) <<< d)
def expandStepA (x M d : ℕ) : ℕ := x - (x &&& M) + ((x &&& M) <<< d)
def expand (M : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => strict (expandStep x (M k) (1 <<< k)) fun y => expand M k y
def expandA (M : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => strict (expandStepA x (M k) (1 <<< k)) fun y => expandA M k y
def pos (s : ℕ → ℕ) (k m : ℕ) : ℕ := m + 2^k * (s m / 2^k)
theorem div_pow_step (v k : ℕ) :
    2^k * (v / 2^k) = 2^(k+1) * (v / 2^(k+1)) + (if v.testBit k then 2^k else 0) := by
  have hk := Nat.two_pow_pos k
  have e2 : 2^(k+1) = 2^k * 2 := pow_succ 2 k
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = v / 2^(k+1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.mod v (2^(k+1)) := ⟨_, rfl⟩
  have hdm : r + 2^(k+1) * Q = v := by rw [hr, hQ]; exact nmod_add_div v _
  have hrl : r < 2^(k+1) := by rw [hr]; exact nmod_lt v (Nat.two_pow_pos _)
  have hbit : v.testBit k = decide (2^k ≤ r) := by rw [hr]; exact bit_mod_iff v k
  have hA : 2^(k+1) * Q = 2 * (2^k * Q) := by rw [e2]; ring
  rw [← hQ, hbit]
  by_cases h : 2^k ≤ r
  · rw [decide_eq_true h, if_pos rfl]
    have hd : v / 2^k = 2*Q + 1 := by
      apply Nat.div_eq_of_lt_le
      · have : (2*Q+1) * 2^k = 2 * (2^k * Q) + 2^k := by ring
        omega
      · have : (2*Q+1+1) * 2^k = 2 * (2^k * Q) + 2^k + 2^k := by ring
        omega
    rw [hd, hA]; ring
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    have hd : v / 2^k = 2*Q := by
      apply Nat.div_eq_of_lt_le
      · have : (2*Q) * 2^k = 2 * (2^k * Q) := by ring
        omega
      · have : (2*Q+1) * 2^k = 2 * (2^k * Q) + 2^k := by ring
        omega
    rw [hd, hA]; ring
theorem pos_succ (s : ℕ → ℕ) (k m : ℕ) :
    pos s k m = pos s (k+1) m + (if (s m).testBit k then 2^k else 0) := by
  unfold pos
  rw [div_pow_step (s m) k]
  ring
theorem pos_zero (s : ℕ → ℕ) (m : ℕ) : pos s 0 m = m + s m := by
  unfold pos
  rw [pow_zero, Nat.div_one, Nat.one_mul]
theorem pos_top {s : ℕ → ℕ} {K m : ℕ} (h : s m < 2^K) : pos s K m = m := by
  unfold pos
  rw [Nat.div_eq_of_lt h, Nat.mul_zero, Nat.add_zero]
theorem pos_inj {s : ℕ → ℕ} (hs : ∀ a b, a ≤ b → s a ≤ s b) (k : ℕ) {a b : ℕ}
    (h : pos s k a = pos s k b) : a = b := by
  unfold pos at h
  have mono (u v : ℕ) (huv : u ≤ v) : 2^k * (s u / 2^k) ≤ 2^k * (s v / 2^k) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (hs u v huv))
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := mono a b hab.le; omega
  · exact hab
  · have := mono b a hab.le; omega
theorem stage_step {s : ℕ → ℕ} {x w Mk k : ℕ}
    (hM : ∀ m, x.testBit m = true → Mk.testBit (pos s (k+1) m) = (s m).testBit k)
    (inv : ∀ q, w.testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s (k+1) m = q) :
    ∀ q, (expandStep w Mk (2^k)).testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s k m = q := by
  intro q
  have hstep : (expandStep w Mk (2^k)).testBit q =
      ((w.testBit q && !Mk.testBit q) ||
        (decide (2^k ≤ q) && (w.testBit (q - 2^k) && Mk.testBit (q - 2^k)))) := by
    simp only [expandStep, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
      ge_iff_le]
    cases w.testBit q <;> cases Mk.testBit q <;> rfl
  rw [hstep]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h3, h4, h5⟩)
    · obtain ⟨m, hm, hp⟩ := (inv q).mp h1
      refine ⟨m, hm, ?_⟩
      have hb : (s m).testBit k = false := by rw [← hM m hm, hp]; exact h2
      rw [pos_succ, hb, if_neg Bool.false_ne_true, Nat.add_zero, hp]
    · obtain ⟨m, hm, hp⟩ := (inv (q - 2^k)).mp h4
      refine ⟨m, hm, ?_⟩
      have hb : (s m).testBit k = true := by rw [← hM m hm, hp]; exact h5
      rw [pos_succ, hb, if_pos rfl, hp]
      omega
  · rintro ⟨m, hm, hp⟩
    have hps := pos_succ s k m
    by_cases hb : (s m).testBit k = true
    · rw [hb, if_pos rfl] at hps
      right
      have hq : pos s (k+1) m = q - 2^k := by omega
      refine ⟨by omega, (inv _).mpr ⟨m, hm, hq⟩, ?_⟩
      rw [← hq, hM m hm, hb]
    · have hb' : (s m).testBit k = false := by simpa using hb
      rw [hb', if_neg Bool.false_ne_true, Nat.add_zero] at hps
      left
      have hq : pos s (k+1) m = q := by omega
      refine ⟨(inv q).mpr ⟨m, hm, hq⟩, ?_⟩
      rw [← hq, hM m hm, hb']
theorem stage_disjoint {s : ℕ → ℕ} (hs : ∀ a b, a ≤ b → s a ≤ s b) {x w Mk k : ℕ}
    (hM : ∀ m, x.testBit m = true → Mk.testBit (pos s (k+1) m) = (s m).testBit k)
    (inv : ∀ q, w.testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s (k+1) m = q) :
    (w ^^^ (w &&& Mk)) &&& ((w &&& Mk) <<< 2^k) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.zero_testBit]
  have hq : ((w ^^^ (w &&& Mk)) &&& ((w &&& Mk) <<< 2^k)).testBit q =
      ((w.testBit q && !Mk.testBit q) &&
        (decide (2^k ≤ q) && (w.testBit (q - 2^k) && Mk.testBit (q - 2^k)))) := by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, ge_iff_le]
    cases w.testBit q <;> cases Mk.testBit q <;> rfl
  rw [hq]
  cases hc : ((w.testBit q && !Mk.testBit q) &&
      (decide (2^k ≤ q) && (w.testBit (q - 2^k) && Mk.testBit (q - 2^k))))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hc
    obtain ⟨m, hm, hp⟩ := (inv q).mp h1
    obtain ⟨m', hm', hp'⟩ := (inv (q - 2^k)).mp h4
    have hb : (s m).testBit k = false := by rw [← hM m hm, hp]; exact h2
    have hb' : (s m').testBit k = true := by rw [← hM m' hm', hp']; exact h5
    have e1 := pos_succ s k m
    have e2 := pos_succ s k m'
    rw [hb, if_neg Bool.false_ne_true, Nat.add_zero, hp] at e1
    rw [hb', if_pos rfl, hp'] at e2
    have he : pos s k m = pos s k m' := by omega
    have := pos_inj hs k he
    rw [this, hb'] at hb
    exact absurd hb (by decide)
theorem expandStepA_eq {x M d : ℕ} (h : (x ^^^ (x &&& M)) &&& ((x &&& M) <<< d) = 0) :
    expandStepA x M d = expandStep x M d := by
  unfold expandStepA expandStep
  rw [sub_and_eq_xor, add_eq_or_of_and_eq_zero _ _ h]
theorem expand_inv (s : ℕ → ℕ) (M : ℕ → ℕ) (x : ℕ) :
    ∀ k (y : ℕ), (∀ j < k, ∀ m, x.testBit m = true → (M j).testBit (pos s (j+1) m) = (s m).testBit j) →
      (∀ q, y.testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s k m = q) →
      ∀ q, (expand M k y).testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s 0 m = q := by
  intro k
  induction k with
  | zero => intro y _ hy; exact hy
  | succ k ih =>
    intro y hM hy
    simp only [expand, strict_eq, Nat.one_shiftLeft]
    exact ih _ (fun j hj => hM j (by omega)) (stage_step (hM k (by omega)) hy)
theorem expandA_eq (s : ℕ → ℕ) (hs : ∀ a b, a ≤ b → s a ≤ s b) (M : ℕ → ℕ) (x : ℕ) :
    ∀ k (y : ℕ), (∀ j < k, ∀ m, x.testBit m = true → (M j).testBit (pos s (j+1) m) = (s m).testBit j) →
      (∀ q, y.testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s k m = q) →
      expandA M k y = expand M k y := by
  intro k
  induction k with
  | zero => intro y _ _; rfl
  | succ k ih =>
    intro y hM hy
    simp only [expandA, expand, strict_eq, Nat.one_shiftLeft]
    rw [expandStepA_eq (stage_disjoint hs (hM k (by omega)) hy)]
    exact ih _ (fun j hj => hM j (by omega)) (stage_step (hM k (by omega)) hy)
theorem shift_inj {s : ℕ → ℕ} (hs : ∀ a b, a ≤ b → s a ≤ s b) {a b : ℕ}
    (h : a + s a = b + s b) : a = b := by
  have h' : pos s 0 a = pos s 0 b := by rw [pos_zero, pos_zero]; exact h
  exact pos_inj hs 0 h'
theorem expand_spec (s : ℕ → ℕ) (hs : ∀ a b, a ≤ b → s a ≤ s b) (M : ℕ → ℕ) (K x : ℕ)
    (hK : ∀ m, x.testBit m = true → s m < 2^K)
    (hM : ∀ k < K, ∀ m, x.testBit m = true → (M k).testBit (pos s (k+1) m) = (s m).testBit k) :
    (∀ m, (expand M K x).testBit (m + s m) = x.testBit m) ∧
    (∀ q, (expand M K x).testBit q = true → ∃ m, x.testBit m = true ∧ m + s m = q) := by
  have base : ∀ q, x.testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s K m = q := by
    intro q
    constructor
    · intro h; exact ⟨q, h, pos_top (hK q h)⟩
    · rintro ⟨m, hm, hp⟩; rw [← hp, pos_top (hK m hm)]; exact hm
  have inv := expand_inv s M x K x hM base
  simp only [pos_zero] at inv
  refine ⟨fun m => ?_, fun q hq => (inv q).mp hq⟩
  cases hxm : x.testBit m
  · cases h : (expand M K x).testBit (m + s m)
    · rfl
    · obtain ⟨m', hm', he⟩ := (inv _).mp h
      have e := shift_inj hs he
      rw [e, hxm] at hm'
      exact absurd hm' (by decide)
  · exact (inv _).mpr ⟨m, hxm, rfl⟩
theorem expandA_spec (s : ℕ → ℕ) (hs : ∀ a b, a ≤ b → s a ≤ s b) (M : ℕ → ℕ) (K x : ℕ)
    (hK : ∀ m, x.testBit m = true → s m < 2^K)
    (hM : ∀ k < K, ∀ m, x.testBit m = true → (M k).testBit (pos s (k+1) m) = (s m).testBit k) :
    (∀ m, (expandA M K x).testBit (m + s m) = x.testBit m) ∧
    (∀ q, (expandA M K x).testBit q = true → ∃ m, x.testBit m = true ∧ m + s m = q) := by
  have base : ∀ q, x.testBit q = true ↔ ∃ m, x.testBit m = true ∧ pos s K m = q := by
    intro q
    constructor
    · intro h; exact ⟨q, h, pos_top (hK q h)⟩
    · rintro ⟨m, hm, hp⟩; rw [← hp, pos_top (hK m hm)]; exact hm
  rw [expandA_eq s hs M x K x hM base]
  exact expand_spec s hs M K x hK hM
end CutSound.Swar
end
section
namespace CutSound.SwarSieve
open CutSound.Word CutSound.SwarWord
theorem nmod_dvd_iff {k n m : ℕ} (h : k ∣ n) : k ∣ Nat.mod m n ↔ k ∣ m := Nat.dvd_mod_iff h
theorem nmod_mod_add (M u p : ℕ) : Nat.mod (Nat.mod M p + u) p = Nat.mod (M + u) p :=
  Nat.mod_add_mod ..
theorem nmod_add_nmod (M u p : ℕ) : Nat.mod (M + Nat.mod u p) p = Nat.mod (M + u) p :=
  Nat.add_mod_mod ..
theorem nmod_nmod_of_dvd (u : ℕ) {q P : ℕ} (h : q ∣ P) : Nat.mod (Nat.mod u P) q = Nat.mod u q :=
  Nat.mod_mod_of_dvd u h
theorem nmod_sub {a p : ℕ} (h1 : p ≤ a) (h2 : a < 2 * p) : Nat.mod a p = a - p := by
  have e := nmod_add_mul (a - p) p 1
  rw [show a - p + p * 1 = a by omega, nmod_of_lt (show a - p < p by omega)] at e
  exact e
theorem nmod_sub_dvd {p c k : ℕ} (hpc : p ∣ c) (h : c ≤ k) : Nat.mod (k - c) p = Nat.mod k p := by
  obtain ⟨t, ht⟩ := hpc
  have e := nmod_add_mul (k - c) p t
  rw [← ht, show k - c + c = k by omega] at e
  exact e.symm
theorem lowMask_bit (k i : ℕ) : (lowMask k).testBit i = decide (i < k) := by
  rw [lowMask_eq, Nat.testBit_two_pow_sub_one]
theorem one_bit (j : ℕ) : (1:ℕ).testBit j = true ↔ j = 0 := by
  rw [show (1:ℕ) = 2^0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor <;> intro h <;> omega
theorem bits_lt {x p : ℕ} (h : ∀ u, x.testBit u = true → u < p) : x < 2^p := by
  apply Nat.lt_pow_two_of_testBit
  intro u hu
  cases hb : x.testBit u
  · rfl
  · exact absurd (h u hb) (by omega)
theorem ones_bit (w n t : ℕ) : (ones w n).testBit t = true ↔ t < w * n ∧ Nat.mod t w = 0 := by
  rcases Nat.eq_zero_or_pos w with h0 | wp
  · subst h0
    have h : ones 0 n = 0 := by simp [ones]
    rw [h, Nat.zero_testBit, Nat.zero_mul]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1 (Nat.not_lt_zero t)⟩
  · have hf : ∀ r < n, (fun _ => 1) r < 2^w := fun r _ => by
      have h2 : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by decide) wp
      show 1 < 2^w
      rw [pow_one] at h2
      omega
    rw [ones_eq w n wp]
    show (word (2^w) n (fun _ => 1)).testBit t = true ↔ _
    by_cases ht : t < w * n
    · have eq : w * (t / w) + Nat.mod t w = t := Nat.div_add_mod t w
      have hi : t / w < n := (Nat.div_lt_iff_lt_mul wp).mpr (by rwa [Nat.mul_comm])
      have hj : Nat.mod t w < w := Nat.mod_lt _ wp
      have hb := word_testBit (fun _ => 1) hf hi hj
      rw [eq] at hb
      rw [hb]
      exact (one_bit _).trans ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
    · rw [high_bit _ hf (by omega)]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1 ht⟩
theorem strike_bit (x m i : ℕ) : (x - (x &&& m)).testBit i = (x.testBit i && !m.testBit i) := by
  rw [CutSound.Swar.sub_and_eq_xor, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases m.testBit i <;> rfl
theorem chunk_bit (F a C i : ℕ) :
    ((F >>> a) &&& lowMask C).testBit i = (decide (i < C) && F.testBit (a + i)) := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight, lowMask_bit, Bool.and_comm]
theorem chunk_of_bits {F : ℕ} {B : ℕ → Prop} (hF : ∀ u, F.testBit u = true ↔ B u) (a C i : ℕ) :
    ((F >>> a) &&& lowMask C).testBit i = true ↔ i < C ∧ B (a + i) := by
  rw [chunk_bit, Bool.and_eq_true, decide_eq_true_eq, hF]
def prodL : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * prodL ps
def strikeAll (P : ℕ) : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => strict (x - (x &&& ones p (P / p))) fun y => strikeAll P ps y
def groupPat (ps : List ℕ) : ℕ := strikeAll (prodL ps) ps (lowMask (prodL ps))
def grow (len : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f+1, c, x => if len ≤ c then x else strict (x ||| (x <<< c)) fun y => grow len f (2*c) y
def periodic (p x len : ℕ) : ℕ := grow len 40 p x &&& lowMask len
def groupWin (ps : List ℕ) (M L : ℕ) : ℕ :=
  let P := prodL ps
  periodic P (CutSound.Fold.rotr P (Nat.mod M P) (groupPat ps)) L
def roughWin : List (List ℕ) → ℕ → ℕ → ℕ
  | [], _, L => lowMask L
  | g :: gs, M, L => strict (groupWin g M L) fun a => strict (roughWin gs M L) fun b => a &&& b
def wheelGroups : List (List ℕ) := [[2, 3, 5, 7, 11, 13], [17, 19, 23, 41], [29, 31, 37]]
def rough (M L : ℕ) : ℕ := roughWin wheelGroups M L
def classWord (q c P : ℕ) : ℕ := ones q (P / q) <<< c
def classPat (q c P : ℕ) (ps : List ℕ) : ℕ := strikeAll P ps (classWord q c P)
def classWin (q c P : ℕ) (ps : List ℕ) (M L : ℕ) : ℕ :=
  periodic P (CutSound.Fold.rotr P (Nat.mod M P) (classPat q c P ps)) L
theorem dvd_prodL : ∀ {ps : List ℕ} {p : ℕ}, p ∈ ps → p ∣ prodL ps
  | [], _, h => by simp at h
  | q :: ps, p, h => by
    rcases List.mem_cons.mp h with e | h'
    · rw [e]; exact dvd_mul_right q (prodL ps)
    · exact dvd_mul_of_dvd_right (dvd_prodL h') q
theorem prodL_pos : ∀ {ps : List ℕ}, (∀ p ∈ ps, 0 < p) → 0 < prodL ps
  | [], _ => Nat.one_pos
  | p :: ps, h => Nat.mul_pos (h p (by simp)) (prodL_pos fun q hq => h q (by simp [hq]))
theorem strikeAll_bit (P : ℕ) : ∀ (ps : List ℕ) (x i : ℕ),
    (strikeAll P ps x).testBit i = true ↔
      x.testBit i = true ∧ ∀ p ∈ ps, ¬ (i < p * (P / p) ∧ Nat.mod i p = 0)
  | [], x, i => by simp [strikeAll]
  | p :: ps, x, i => by
    simp only [strikeAll, strict_eq]
    rw [strikeAll_bit P ps, strike_bit, List.forall_mem_cons, ← ones_bit]
    cases x.testBit i <;> cases (ones p (P / p)).testBit i <;> simp
theorem groupPat_bit (ps : List ℕ) (u : ℕ) :
    (groupPat ps).testBit u = true ↔ u < prodL ps ∧ ∀ p ∈ ps, ¬ p ∣ u := by
  rw [groupPat, strikeAll_bit, lowMask_bit, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun p hp hd => h3 p hp
      ⟨by rw [Nat.mul_div_cancel' (dvd_prodL hp)]; exact h1, Nat.mod_eq_zero_of_dvd hd⟩⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun p hp hd => h3 p hp (Nat.dvd_of_mod_eq_zero hd.2)⟩
theorem classWord_bit {q c P : ℕ} (hc : c < q) (hq : q ∣ P) (u : ℕ) :
    (classWord q c P).testBit u = true ↔ u < P ∧ Nat.mod u q = c := by
  obtain ⟨K, rfl⟩ := hq
  have hqp : 0 < q := by omega
  have hK : q * K / q = K := Nat.mul_div_cancel_left K hqp
  rw [classWord, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ones_bit, hK]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e2 := nmod_add_div (u - c) q
    rw [h3, Nat.zero_add] at e2
    have hlt : (u - c) / q < K := by
      by_contra hcon
      have := Nat.mul_le_mul_left q (Nat.not_lt.mp hcon)
      omega
    have hle := Nat.mul_le_mul_left q (show (u - c) / q + 1 ≤ K by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    refine ⟨by omega, ?_⟩
    have e := nmod_mod_add (u - c) c q
    rw [h3, Nat.zero_add, nmod_of_lt hc, show u - c + c = u by omega] at e
    exact e.symm
  · rintro ⟨h1, h2⟩
    have e1 := nmod_add_div u q
    rw [h2] at e1
    refine ⟨by omega, by omega, ?_⟩
    rw [show u - c = q * (u / q) by omega]
    exact Nat.mul_mod_right q (u / q)
theorem classPat_bit {q c P : ℕ} {ps : List ℕ} (hc : c < q) (hq : q ∣ P)
    (hps : ∀ p ∈ ps, p ∣ P) (u : ℕ) :
    (classPat q c P ps).testBit u = true ↔ u < P ∧ Nat.mod u q = c ∧ ∀ p ∈ ps, ¬ p ∣ u := by
  rw [classPat, strikeAll_bit, classWord_bit hc hq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun p hp hd => h3 p hp
      ⟨by rw [Nat.mul_div_cancel' (hps p hp)]; exact h1, Nat.mod_eq_zero_of_dvd hd⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun p hp hd => h3 p hp (Nat.dvd_of_mod_eq_zero hd.2)⟩
theorem rotr_bit {p r x : ℕ} (hx : x < 2^p) (hr : r ≤ p) (i : ℕ) :
    (CutSound.Fold.rotr p r x).testBit i = (decide (i < p) && x.testBit (Nat.mod (r + i) p)) := by
  have hhigh : ∀ k, p ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  rw [CutSound.Fold.rotr, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.testBit_and, lowMask_bit]
  by_cases h1 : r + i < p
  · rw [nmod_of_lt h1, decide_eq_false (show ¬ (i ≥ p - r) by omega),
      decide_eq_true (show i < p by omega), Bool.false_and, Bool.or_false, Bool.true_and]
  · have h3 : x.testBit (r + i) = false := hhigh (r + i) (by omega)
    by_cases h2 : i < p
    · have e : Nat.mod (r + i) p = i - (p - r) := by
        rw [nmod_sub (by omega) (by omega)]
        omega
      rw [h3, e, decide_eq_true (show i ≥ p - r by omega),
        decide_eq_true (show i - (p - r) < r by omega), decide_eq_true h2, Bool.false_or,
        Bool.true_and, Bool.and_true, Bool.true_and]
    · rw [h3, decide_eq_false (show ¬ (i - (p - r) < r) by omega), decide_eq_false h2,
        Bool.false_or, Bool.and_false, Bool.and_false, Bool.false_and]
theorem grow_bit {p : ℕ} {Q : ℕ → Prop} (len : ℕ) : ∀ (f c x : ℕ), 0 < c → p ∣ c →
    (∀ i, x.testBit i = true ↔ i < c ∧ Q (Nat.mod i p)) → len ≤ c * 2^f →
    ∀ i, i < len → ((grow len f c x).testBit i = true ↔ Q (Nat.mod i p))
  | 0, c, x, _, _, hx, hlen, i, hi => by
    have hc : len ≤ c := by simpa using hlen
    simp only [grow]
    rw [hx i]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  | f+1, c, x, hc, hpc, hx, hlen, i, hi => by
    by_cases hle : len ≤ c
    · simp only [grow]
      rw [if_pos hle, hx i]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    · simp only [grow]
      rw [if_neg hle, strict_eq]
      refine grow_bit len f (2*c) _ (by omega) (dvd_mul_of_dvd_right hpc 2) ?_ ?_ i hi
      · intro k
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        by_cases hk : c ≤ k
        · have hxk : x.testBit k = false := by
            cases hb : x.testBit k
            · rfl
            · exact absurd ((hx k).mp hb).1 (by omega)
          rw [hxk, hx (k - c), nmod_sub_dvd hpc hk]
          constructor
          · rintro (h | ⟨_, h1, h2⟩)
            · exact absurd h Bool.false_ne_true
            · exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨hk, by omega, h2⟩
        · rw [hx k]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h, _⟩)
            · exact ⟨by omega, h2⟩
            · exact absurd h hk
          · rintro ⟨_, h2⟩
            exact Or.inl ⟨by omega, h2⟩
      · calc len ≤ c * 2^(f+1) := hlen
          _ = 2 * c * 2^f := by ring
theorem periodic_bit {p x len : ℕ} {Q : ℕ → Prop} (hp : 0 < p)
    (hx : ∀ u, x.testBit u = true ↔ u < p ∧ Q u) (hlen : len ≤ p * 2^40) (i : ℕ) :
    (periodic p x len).testBit i = true ↔ i < len ∧ Q (Nat.mod i p) := by
  have hx' : ∀ u, x.testBit u = true ↔ u < p ∧ Q (Nat.mod u p) := fun u => by
    rw [hx u]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [nmod_of_lt h1]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [nmod_of_lt h1] at h2; exact h2⟩
  unfold periodic
  rw [Nat.testBit_and, lowMask_bit, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hi : i < len
  · rw [grow_bit len 40 p x hp (dvd_refl p) hx' hlen i hi]
    exact And.comm
  · exact ⟨fun h => absurd h.2 hi, fun h => absurd h.1 hi⟩
theorem window_bit {p x M L : ℕ} {Q : ℕ → Prop} (hp : 0 < p)
    (hx : ∀ u, x.testBit u = true ↔ u < p ∧ Q u) (hQ : ∀ u, Q (Nat.mod u p) ↔ Q u)
    (hL : L ≤ p * 2^40) (i : ℕ) :
    (periodic p (CutSound.Fold.rotr p (Nat.mod M p) x) L).testBit i = true ↔ i < L ∧ Q (M + i) := by
  have hlt : x < 2^p := bits_lt (fun u hu => ((hx u).mp hu).1)
  have hy : ∀ u, (CutSound.Fold.rotr p (Nat.mod M p) x).testBit u = true ↔ u < p ∧ Q (M + u) :=
    fun u => by
      rw [rotr_bit hlt (nmod_lt M hp).le, Bool.and_eq_true, decide_eq_true_eq, hx, nmod_mod_add,
        hQ (M + u)]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, nmod_lt _ hp, h.2⟩⟩
  have key : ∀ j, Q (M + Nat.mod j p) ↔ Q (M + j) := fun j => by
    rw [← hQ (M + Nat.mod j p), nmod_add_nmod, hQ (M + j)]
  exact (periodic_bit hp hy hL i).trans (and_congr Iff.rfl (key i))
theorem groupWin_bit (ps : List ℕ) (M L : ℕ) (hps : ∀ p ∈ ps, 0 < p) (hL : L ≤ prodL ps * 2^40)
    (i : ℕ) : (groupWin ps M L).testBit i = true ↔ i < L ∧ ∀ p ∈ ps, ¬ p ∣ (M + i) := by
  have hQ : ∀ u, (∀ p ∈ ps, ¬ p ∣ Nat.mod u (prodL ps)) ↔ (∀ p ∈ ps, ¬ p ∣ u) := fun u =>
    forall_congr' fun p => imp_congr_right fun hp => not_congr (nmod_dvd_iff (dvd_prodL hp))
  simp only [groupWin]
  exact window_bit (prodL_pos hps) (groupPat_bit ps) hQ hL i
theorem roughWin_bit : ∀ (gs : List (List ℕ)) (M L : ℕ), (∀ g ∈ gs, ∀ p ∈ g, 0 < p) →
    (∀ g ∈ gs, L ≤ prodL g * 2^40) → ∀ i,
    ((roughWin gs M L).testBit i = true ↔ i < L ∧ ∀ g ∈ gs, ∀ p ∈ g, ¬ p ∣ (M + i))
  | [], M, L, _, _, i => by simp [roughWin, lowMask_bit]
  | g :: gs, M, L, hpos, hlen, i => by
    simp only [roughWin, strict_eq, Nat.testBit_and, Bool.and_eq_true]
    rw [groupWin_bit g M L (hpos g (by simp)) (hlen g (by simp)) i,
      roughWin_bit gs M L (fun h hh => hpos h (by simp [hh])) (fun h hh => hlen h (by simp [hh])) i,
      List.forall_mem_cons]
    exact ⟨fun ⟨⟨a, b⟩, ⟨_, c⟩⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, ⟨a, c⟩⟩⟩
theorem wheel_pos : ∀ g ∈ wheelGroups, ∀ p ∈ g, 0 < p := by decide +kernel
theorem wheel_len : ∀ g ∈ wheelGroups, 30030 ≤ prodL g := by decide +kernel
theorem rough_bit (M L i : ℕ) (hL : L ≤ 30030 * 2^40) :
    (rough M L).testBit i = true ↔ i < L ∧ ∀ g ∈ wheelGroups, ∀ p ∈ g, ¬ p ∣ (M + i) :=
  roughWin_bit wheelGroups M L wheel_pos
    (fun g hg => hL.trans (Nat.mul_le_mul_right _ (wheel_len g hg))) i
theorem classWin_bit {q c P M L : ℕ} {ps : List ℕ} (hP : 0 < P) (hc : c < q) (hq : q ∣ P)
    (hps : ∀ p ∈ ps, p ∣ P) (hL : L ≤ P * 2^40) (i : ℕ) :
    (classWin q c P ps M L).testBit i = true ↔
      i < L ∧ Nat.mod (M + i) q = c ∧ ∀ p ∈ ps, ¬ p ∣ (M + i) := by
  have hQ : ∀ u, (Nat.mod (Nat.mod u P) q = c ∧ ∀ p ∈ ps, ¬ p ∣ Nat.mod u P) ↔
      (Nat.mod u q = c ∧ ∀ p ∈ ps, ¬ p ∣ u) := fun u => by
    rw [nmod_nmod_of_dvd u hq]
    exact and_congr Iff.rfl
      (forall_congr' fun p => imp_congr_right fun hp => not_congr (nmod_dvd_iff (hps p hp)))
  exact window_bit hP (classPat_bit hc hq hps) hQ hL i
theorem coprime_prodL_iff : ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime) → ∀ n : ℕ,
    (n.Coprime (prodL ps) ↔ ∀ p ∈ ps, ¬ p ∣ n)
  | [], _, n => by simp [prodL]
  | p :: ps, hps, n => by
    have hp : p.Prime := hps p (by simp)
    simp only [prodL]
    rw [Nat.coprime_mul_iff_right, coprime_prodL_iff (fun q hq => hps q (by simp [hq])) n,
      List.forall_mem_cons, Nat.coprime_comm, hp.coprime_iff_not_dvd]
theorem coprime_groups_iff : ∀ {gs : List (List ℕ)}, (∀ g ∈ gs, ∀ p ∈ g, p.Prime) → ∀ n : ℕ,
    (n.Coprime (prodL (gs.map prodL)) ↔ ∀ g ∈ gs, ∀ p ∈ g, ¬ p ∣ n)
  | [], _, n => by simp [prodL]
  | g :: gs, hps, n => by
    simp only [List.map_cons, prodL]
    rw [Nat.coprime_mul_iff_right, coprime_prodL_iff (hps g (by simp)) n,
      coprime_groups_iff (fun h hh => hps h (by simp [hh])) n, List.forall_mem_cons]
theorem wheel_check : ∀ g ∈ wheelGroups, ∀ p ∈ g, 2 ≤ p ∧ ∀ m < p, 2 ≤ m → ¬ m ∣ p := by
  decide +kernel
theorem wheel_prime : ∀ g ∈ wheelGroups, ∀ p ∈ g, p.Prime := fun g hg p hp =>
  Nat.prime_def_lt'.mpr ⟨(wheel_check g hg p hp).1, fun m h2 hm => (wheel_check g hg p hp).2 m hm h2⟩
def wheelProd : ℕ := prodL (wheelGroups.map prodL)
theorem wheelProd_eq : wheelProd = 304250263527210 := by decide +kernel
theorem wheelProd_945 : wheelProd * 945 = 287516499033213450 := by decide +kernel
theorem coprime_945 (n : ℕ) : n.Coprime (wheelProd * 945) ↔ n.Coprime wheelProd := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, Nat.Coprime.coprime_dvd_right
      (show 945 ∣ wheelProd^3 by rw [wheelProd_eq]; decide +kernel) (Nat.Coprime.pow_right 3 h)⟩
theorem rough_coprime (M L i : ℕ) (hL : L ≤ 30030 * 2^40) :
    (rough M L).testBit i = true ↔ i < L ∧ (M + i).Coprime wheelProd := by
  rw [rough_bit M L i hL, wheelProd, coprime_groups_iff wheel_prime]
end CutSound.SwarSieve
end
section
noncomputable section
namespace CutSound.PagesWord
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW
theorem plm (k : ℕ) : Pilot.lowMask k = lowMask k := rfl
theorem pones (w n : ℕ) : Pilot.ones w n = ones w n := rfl
theorem grow_link (len : ℕ) : ∀ f c x : ℕ, Pilot.grow len f c x = SwarSieve.grow len f c x
  | 0, _, _ => rfl
  | f+1, c, x => by
    simp only [Pilot.grow, SwarSieve.grow, grow_link len f, Pilot.natStrict, strict]
theorem periodic_link (p x len : ℕ) : Pilot.periodic p x len = SwarSieve.periodic p x len := by
  simp only [Pilot.periodic, SwarSieve.periodic, grow_link, plm]
theorem rep_packed (w n : ℕ) (f : ℕ → ℕ) : Rep w n (packed w n f) (fun L => (f L : ℤ)) := by
  unfold Rep Int.ModEq
  rw [word_cast]
theorem rep_mod {w n e : ℕ} {v : ℕ → ℤ} (h : Rep w n e v) : Rep w n (Nat.mod e (2^(w*n))) v := by
  unfold Rep at *
  have h1 : ((Nat.mod e (2^(w*n)) : ℕ) : ℤ) = Int.emod (e : ℤ) (((2^(w*n) : ℕ)) : ℤ) :=
    Int.natCast_mod e (2^(w*n))
  have hm : ((2^(w*n) : ℕ) : ℤ) = (2:ℤ)^(w*n) := by push_cast <;> ring
  rw [h1, hm]
  exact (Int.mod_modEq _ _).trans h
theorem rep_lm {w n e : ℕ} {v : ℕ → ℤ} (h : Rep w n e v) : Rep w n (e &&& Pilot.lowMask (w*n)) v := by
  have e1 : e &&& Pilot.lowMask (w*n) = Nat.mod e (2^(w*n)) := and_lowMask e (w*n)
  rw [e1]
  exact rep_mod h
theorem lm_le (e k : ℕ) : e &&& Pilot.lowMask k ≤ Pilot.lowMask k := Nat.and_le_right
theorem lm_succ (k : ℕ) : Pilot.lowMask k + 1 = 2^k := by
  have e : Pilot.lowMask k = 2^k - 1 := lowMask_eq k
  have := Nat.two_pow_pos k
  omega
theorem rep_scal {w n x : ℕ} (c : ℕ) {a : ℕ → ℤ} (h : Rep w n x a) :
    Rep w n (x * c) (fun L => a L * (c : ℤ)) := by
  unfold Rep at *
  rw [Nat.cast_mul, ← gword_mulc]
  exact h.mul_right _
theorem smulZ_rep {w n x : ℕ} (p q : ℕ) {a : ℕ → ℤ} (hx : x ≤ Pilot.lowMask (w*n)) (h : Rep w n x a) :
    Rep w n (Pilot.Nodes.smulZ (Pilot.lowMask (w*n)) p q x) (fun L => ((p:ℤ) - q) * a L) := by
  have hM := lm_succ (w*n)
  have hq : x * q ≤ x * p + (Pilot.lowMask (w*n) + 1) * q :=
    le_trans (Nat.mul_le_mul_right q (by omega : x ≤ Pilot.lowMask (w*n) + 1)) (Nat.le_add_left _ _)
  unfold Pilot.Nodes.smulZ
  apply rep_lm
  unfold Rep at *
  have hcast : ((x * p + (Pilot.lowMask (w*n) + 1) * q - x * q : ℕ) : ℤ) =
      (x:ℤ) * p + (2:ℤ)^(w*n) * q - x * q := by
    rw [Nat.cast_sub hq, hM]
    push_cast <;> ring
  rw [hcast, ← gword_smul]
  have h1 := h.mul_left ((p:ℤ) - q)
  refine Int.ModEq.trans ?_ h1
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(q:ℤ), by ring⟩
theorem ones_rep (w n : ℕ) (hw : 0 < w) : Rep w n (Pilot.ones w n) (fun _ => 1) := by
  have e : Pilot.ones w n = packed w n (fun _ => 1) := ones_eq w n hw
  rw [e]
  exact rep_congr (rep_packed w n (fun _ => 1)) (fun L _ => by norm_num)
theorem run_rep (w n x : ℕ) (hw : 0 < w) {a : ℕ → ℤ} (h : Rep w n x a) :
    Rep w n (Pilot.Nodes.run w n (Pilot.lowMask (w*n)) x) (fun m => ∑ L ∈ range m, a L) := by
  unfold Pilot.Nodes.run
  apply rep_lm
  have h1 : Rep w n ((x <<< w) &&& Pilot.lowMask (w*n)) (lsZ a) := rep_lm (rep_shl h)
  have h2 := rep_mul h1 (ones_rep w n hw)
  apply rep_congr h2
  intro m _
  unfold cv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp [lsZ]
theorem ramp_rep (w n : ℕ) (hw : 0 < w) :
    Rep w n (Pilot.Nodes.ramp w n (Pilot.lowMask (w*n))) (fun L => (L : ℤ)) := by
  unfold Pilot.Nodes.ramp
  apply rep_lm
  have h1 := rep_shl (rep_mul (ones_rep w n hw) (ones_rep w n hw))
  apply rep_congr h1
  intro L _
  have hc : ∀ m : ℕ, cv (fun _ => (1:ℤ)) (fun _ => (1:ℤ)) m = (m : ℤ) + 1 := by
    intro m
    unfold cv
    simp
  unfold lsZ
  split_ifs with h2
  · rw [hc, Nat.cast_sub h2]
    push_cast <;> ring
  · have h3 : L = 0 := by omega
    subst h3
    simp
theorem shr_packed (w l h : ℕ) (g : ℕ → ℕ) (hg : Fits w l g) :
    packed w (l + h) g >>> (w*l) = packed w h (fun j => g (l + j)) := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold packed
  rw [word_split, ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (packed_lt w l g hg), Nat.zero_add]
theorem mask_packed (w n e : ℕ) (g : ℕ → ℕ) (hg : Fits w n g) :
    packed w (n + e) g &&& Pilot.lowMask (w*n) = packed w n g := by
  have e1 : packed w (n + e) g &&& Pilot.lowMask (w*n) = Nat.mod (packed w (n + e) g) (2^(w*n)) :=
    and_lowMask _ _
  rw [e1]
  unfold packed
  rw [word_split, ← pow_mul, lmod_add_mul]
  exact lmod_of_lt (packed_lt w n g hg)
theorem mv_packed (w n up dn : ℕ) (hd : dn ≤ n) (f : ℕ → ℕ) (hf : Fits w n f) :
    Pilot.Nodes.mv w (Pilot.lowMask (w*n)) up dn (packed w n f) =
      packed w n (fun L => if L + dn < n ∧ up ≤ L + dn then f (L + dn - up) else 0) := by
  have hG : Fits w n (fun i => if up ≤ i then f (i - up) else 0) := by
    intro i hi
    dsimp only
    split
    · exact hf (i - up) (by omega)
    · exact Nat.two_pow_pos w
  have e1 : (packed w n f <<< (w*up)) &&& Pilot.lowMask (w*n) =
      packed w n (fun i => if up ≤ i then f (i - up) else 0) := by
    rw [Nat.shiftLeft_eq, packed_shift, Nat.add_comm up n]
    exact mask_packed w n up _ hG
  have e2 : packed w n (fun i => if up ≤ i then f (i - up) else 0) =
      packed w (dn + (n - dn)) (fun i => if up ≤ i then f (i - up) else 0) := by
    rw [Nat.add_sub_of_le hd]
  have hGd : Fits w dn (fun i => if up ≤ i then f (i - up) else 0) := fun i hi => hG i (by omega)
  have e3 := shr_packed w dn (n - dn) _ hGd
  have e4 := packed_extend w (n - dn) dn (fun j => if up ≤ dn + j then f (dn + j - up) else 0)
  rw [Nat.sub_add_cancel hd] at e4
  show (packed w n f <<< (w*up) &&& Pilot.lowMask (w*n)) >>> (w*dn) = _
  rw [e1, e2, e3, e4]
  apply pack_congr
  intro L _
  by_cases h1 : L < n - dn
  · rw [if_pos h1]
    by_cases h2 : up ≤ dn + L
    · rw [if_pos h2, if_pos ⟨by omega, by omega⟩, Nat.add_comm dn L]
    · rw [if_neg h2, if_neg (fun hh => h2 (by omega))]
  · rw [if_neg h1, if_neg (fun hh => h1 (by omega))]
def bitP (b L : ℕ) : Bool := decide (2^b ≤ Nat.mod L (2 * 2^b))
theorem mod_split (L h : ℕ) : Nat.mod L (2^(h+1)) = Nat.mod L (2^h) + 2^h * Nat.mod (L / 2^h) 2 := by
  have e1 : Nat.mod L (2^h) + 2^h * (L / 2^h) = L := Nat.mod_add_div L (2^h)
  have e2 : Nat.mod (L / 2^h) 2 + 2 * ((L / 2^h) / 2) = L / 2^h := Nat.mod_add_div (L / 2^h) 2
  have hr : Nat.mod L (2^h) < 2^h := Nat.mod_lt L (Nat.two_pow_pos h)
  have hd : Nat.mod (L / 2^h) 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hsum : Nat.mod L (2^h) + 2^h * Nat.mod (L / 2^h) 2 < 2^(h+1) := by
    have h1 : 2^h * Nat.mod (L / 2^h) 2 ≤ 2^h * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]
    linarith
  have hL : L = (Nat.mod L (2^h) + 2^h * Nat.mod (L / 2^h) 2) + 2^(h+1) * ((L / 2^h) / 2) := by
    calc L = Nat.mod L (2^h) + 2^h * (L / 2^h) := e1.symm
      _ = Nat.mod L (2^h) + 2^h * (Nat.mod (L / 2^h) 2 + 2 * ((L / 2^h) / 2)) := by rw [e2]
      _ = (Nat.mod L (2^h) + 2^h * Nat.mod (L / 2^h) 2) + 2^(h+1) * ((L / 2^h) / 2) := by ring
  conv_lhs => rw [hL]
  rw [lmod_add_mul, lmod_of_lt hsum]
theorem bitP_val (L h : ℕ) : (if bitP h L then 1 else 0) * 2^h + Nat.mod L (2^h) = Nat.mod L (2^(h+1)) := by
  unfold bitP
  have hs := mod_split L h
  have h2 : Nat.mod L (2 * 2^h) = Nat.mod L (2^(h+1)) := by rw [pow_succ']
  have hr : Nat.mod L (2^h) < 2^h := Nat.mod_lt L (Nat.two_pow_pos h)
  have hd : Nat.mod (L / 2^h) 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [h2, hs]
  rcases (show Nat.mod (L / 2^h) 2 = 0 ∨ Nat.mod (L / 2^h) 2 = 1 by omega) with e | e
  · rw [e, Nat.mul_zero, Nat.add_zero, if_neg (by simp only [decide_eq_true_eq]; omega)]
    ring
  · rw [e, Nat.mul_one, if_pos (by simp only [decide_eq_true_eq]; omega)]
    ring
theorem lane_mod (w i j m : ℕ) (hj : j < w) (hm : 0 < m) : Nat.mod (w*i + j) (w*m) = w * Nat.mod i m + j := by
  have e1 : Nat.mod i m + m * (i / m) = i := Nat.mod_add_div i m
  have hr : Nat.mod i m < m := Nat.mod_lt i hm
  have hlt : w * Nat.mod i m + j < w * m := by
    have h1 : w * (Nat.mod i m + 1) ≤ w * m := Nat.mul_le_mul_left w hr
    have h2 : w * (Nat.mod i m + 1) = w * Nat.mod i m + w := by ring
    omega
  have hsplit : w*i + j = (w * Nat.mod i m + j) + (w*m) * (i / m) := by
    calc w*i + j = w*(Nat.mod i m + m*(i/m)) + j := by rw [e1]
      _ = (w * Nat.mod i m + j) + (w*m) * (i / m) := by ring
  rw [hsplit, lmod_add_mul, lmod_of_lt hlt]
theorem bit_iff (w i j b : ℕ) (hj : j < w) :
    w * 2^b ≤ Nat.mod (w*i + j) (w*(2*2^b)) ↔ 2^b ≤ Nat.mod i (2*2^b) := by
  rw [lane_mod w i j (2*2^b) hj (by positivity)]
  constructor
  · intro h
    by_contra hc
    have hc' : Nat.mod i (2*2^b) + 1 ≤ 2^b := by omega
    have h1 : w * (Nat.mod i (2*2^b) + 1) ≤ w * 2^b := Nat.mul_le_mul_left w hc'
    have h2 : w * (Nat.mod i (2*2^b) + 1) = w * Nat.mod i (2*2^b) + w := by ring
    omega
  · intro h
    exact le_trans (Nat.mul_le_mul_left w h) (Nat.le_add_right _ _)
theorem mask_lane_bit (w j : ℕ) (hj : j < w) (c : Bool) :
    (if c then 2^w - 1 else 0).testBit j = c := by
  cases c <;> simp [Nat.testBit_two_pow_sub_one, hj]
theorem bitMask_eq (w n b : ℕ) (hw : 0 < w) (hn : n ≤ 2^40) :
    Pilot.Nodes.bitMask w n b = packed w n (fun L => if bitP b L then 2^w - 1 else 0) := by
  have hfit : Fits w n (fun L => if bitP b L then 2^w - 1 else 0) := by
    intro i _
    have := Nat.two_pow_pos w
    dsimp only
    split <;> omega
  have hb : Pilot.Nodes.bitMask w n b =
      SwarSieve.periodic (w * (2 * 2^b)) (lowMask (w * 2^b) <<< (w * 2^b)) (w * n) := by
    simp only [Pilot.Nodes.bitMask, periodic_link, Nat.one_shiftLeft, plm]
  have hp : 0 < w * (2 * 2^b) := by positivity
  have hx : ∀ u, (lowMask (w * 2^b) <<< (w * 2^b)).testBit u = true ↔
      u < w * (2 * 2^b) ∧ w * 2^b ≤ u := by
    intro u
    rw [Nat.testBit_shiftLeft, SwarSieve.lowMask_bit, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq]
    have e : w * (2 * 2^b) = 2 * (w * 2^b) := by ring
    rw [e]
    generalize w * 2^b = K
    omega
  have hlen : w * n ≤ w * (2 * 2^b) * 2^40 := by
    have h1 : 1 ≤ 2 * 2^b := by have := Nat.two_pow_pos b; omega
    have h2 : n ≤ (2 * 2^b) * 2^40 := le_trans hn (Nat.le_mul_of_pos_left (2^40) (by omega))
    calc w * n ≤ w * ((2 * 2^b) * 2^40) := Nat.mul_le_mul_left w h2
      _ = w * (2 * 2^b) * 2^40 := by ring
  have hbit := fun t => SwarSieve.periodic_bit (Q := fun u => w * 2^b ≤ u) hp hx hlen t
  rw [hb]
  apply word_eq_of_testBit hw _ hfit
  · intro i hi j hj
    rw [mask_lane_bit w j hj]
    apply Bool.eq_iff_iff.mpr
    rw [hbit (w*i + j)]
    have hlt : w*i + j < w*n := by
      have hi' : i + 1 ≤ n := hi
      have h1 : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left w hi'
      have h2 : w * (i + 1) = w * i + w := by ring
      omega
    unfold bitP
    rw [decide_eq_true_eq]
    exact ⟨fun h => (bit_iff w i j b hj).mp h.2, fun h => ⟨hlt, (bit_iff w i j b hj).mpr h⟩⟩
  · intro t ht
    cases hc : (SwarSieve.periodic (w * (2 * 2^b)) (lowMask (w * 2^b) <<< (w * 2^b)) (w * n)).testBit t
    · rfl
    · exact absurd ((hbit t).mp hc).1 (by omega)
theorem hadIdx_packed (w n : ℕ) (hw : 0 < w) (hn : n ≤ 2^40) (f : ℕ → ℕ) (hf : Fits w n f) :
    ∀ h : ℕ, Pilot.Nodes.hadIdx w n (packed w n f) h = packed w n (fun L => Nat.mod L (2^h) * f L)
  | 0 => by
    show 0 = packed w n (fun L => Nat.mod L (2^0) * f L)
    unfold packed word
    symm
    apply Finset.sum_eq_zero
    intro i _
    have e : Nat.mod i (2^0) = 0 := Nat.mod_one i
    show Nat.mod i (2^0) * f i * (2^w)^i = 0
    rw [e, Nat.zero_mul, Nat.zero_mul]
  | h+1 => by
    have step : Pilot.Nodes.hadIdx w n (packed w n f) (h+1) =
        Pilot.Nodes.hadIdx w n (packed w n f) h + ((packed w n f &&& Pilot.Nodes.bitMask w n h) <<< h) := rfl
    rw [step, hadIdx_packed w n hw hn f hf h, bitMask_eq w n h hw hn, word_and_sel hw f hf (bitP h),
      Nat.shiftLeft_eq, pack_scale, pack_add]
    apply pack_congr
    intro L _
    have hv := bitP_val L h
    have hite : (if bitP h L then f L else 0) = (if bitP h L then 1 else 0) * f L := by
      cases bitP h L <;> simp
    rw [hite, ← hv]
    ring
theorem hadIdx_rep (w n h : ℕ) (hw : 0 < w) (hn : n ≤ 2^40) (hh : n ≤ 2^h) (f : ℕ → ℕ) (hf : Fits w n f) :
    Rep w n (Pilot.Nodes.hadIdx w n (packed w n f) h) (fun L => (L : ℤ) * (f L : ℤ)) := by
  rw [hadIdx_packed w n hw hn f hf h]
  apply rep_congr (rep_packed w n _)
  intro L hL
  have e : Nat.mod L (2^h) = L := lmod_of_lt (by omega)
  rw [e, Nat.cast_mul]
end CutSound.PagesWord
end
end
section
noncomputable section
namespace CutSound.PagesShort
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord
theorem rep_zero (w n : ℕ) : Rep w n 0 (fun _ => 0) := by
  have e : packed w n (fun _ => 0) = 0 := by
    simp [packed, word]
  have h := rep_packed w n (fun _ => 0)
  rw [e] at h
  exact rep_congr h (fun L _ => Nat.cast_zero)
theorem toNat_fits {w n : ℕ} {v : ℕ → ℤ} (hv : ∀ i < n, 0 ≤ v i ∧ v i < 2^w) :
    Fits w n (fun i => (v i).toNat) := by
  intro i hi
  have h1 : (((v i).toNat : ℕ) : ℤ) = v i := Int.toNat_of_nonneg (hv i hi).1
  have h2 : (((v i).toNat : ℕ) : ℤ) < ((2^w : ℕ) : ℤ) := by
    rw [h1]
    exact_mod_cast (hv i hi).2
  exact_mod_cast h2
theorem decode_nat (w n V : ℕ) (v : ℕ → ℤ) (hv : ∀ i < n, 0 ≤ v i ∧ v i < 2^w) (h : Rep w n V v) :
    V &&& Pilot.lowMask (w*n) = packed w n (fun i => (v i).toNat) := by
  have hfit : Fits w n (fun i => (v i).toNat) := toNat_fits hv
  have hlt := packed_lt w n _ hfit
  have hr : Rep w n (packed w n (fun i => (v i).toNat)) v :=
    rep_congr (rep_packed w n _) (fun i hi => Int.toNat_of_nonneg (hv i hi).1)
  have h' : (V : ℤ) ≡ gword ((2:ℤ)^w) n v [ZMOD (2:ℤ)^(w*n)] := h
  have hr' : ((packed w n (fun i => (v i).toNat) : ℕ) : ℤ) ≡ gword ((2:ℤ)^w) n v [ZMOD (2:ℤ)^(w*n)] := hr
  have hm : ((2^(w*n) : ℕ) : ℤ) = (2:ℤ)^(w*n) := by push_cast <;> ring
  have e0 : V &&& Pilot.lowMask (w*n) = Nat.mod V (2^(w*n)) := and_lowMask V (w*n)
  have e1 : ((Nat.mod V (2^(w*n)) : ℕ) : ℤ) = Int.emod (V : ℤ) ((2^(w*n) : ℕ) : ℤ) :=
    Int.natCast_mod V (2^(w*n))
  rw [hm] at e1
  have e2 : Int.emod (V : ℤ) ((2:ℤ)^(w*n)) =
      Int.emod ((packed w n (fun i => (v i).toNat) : ℕ) : ℤ) ((2:ℤ)^(w*n)) := h'.trans hr'.symm
  have h1 : ((Nat.mod V (2^(w*n)) : ℕ) : ℤ) = ((packed w n (fun i => (v i).toNat) : ℕ) : ℤ) := by
    rw [e1, e2]
    apply Int.emod_eq_of_lt
    · positivity
    · rw [← hm]; exact_mod_cast hlt
  rw [e0]
  exact_mod_cast h1
theorem decode_le (w n V : ℕ) (v : ℕ → ℤ) (hv : ∀ i < n, 0 ≤ v i ∧ v i < 2^w) (h : Rep w n V v)
    (hV : V ≤ Pilot.lowMask (w*n)) : V = packed w n (fun i => (v i).toNat) := by
  have e0 : V &&& Pilot.lowMask (w*n) = Nat.mod V (2^(w*n)) := and_lowMask V (w*n)
  have hlt : V < 2^(w*n) := by
    have := lm_succ (w*n)
    omega
  rw [← decode_nat w n V v hv h, e0, lmod_of_lt hlt]
theorem cut_rep (w n V : ℕ) (hn4 : 4 ≤ n) (v : ℕ → ℤ) (hv : ∀ i < n, 0 ≤ v i ∧ v i < 2^w)
    (h : Rep w n V v) : Rep w (n-4) ((V &&& Pilot.lowMask (w*n)) >>> (w*4)) (fun j => v (j + 4)) := by
  have hfit : Fits w n (fun i => (v i).toNat) := toNat_fits hv
  have e : 4 + (n - 4) = n := Nat.add_sub_of_le hn4
  have e2 : packed w n (fun i => (v i).toNat) = packed w (4 + (n-4)) (fun i => (v i).toNat) := by
    rw [e]
  rw [decode_nat w n V v hv h, e2,
    shr_packed w 4 (n-4) (fun i => (v i).toNat) (fun i hi => hfit i (by omega))]
  apply rep_congr (rep_packed w (n-4) _)
  intro j hj
  show (((v (4 + j)).toNat : ℕ) : ℤ) = v (j + 4)
  rw [Nat.add_comm 4 j]
  exact Int.toNat_of_nonneg (hv (j + 4) (by omega)).1
theorem ones_le_lm (w n : ℕ) : Pilot.ones w n ≤ Pilot.lowMask (w*n) := by
  unfold Pilot.ones Pilot.lowMask
  exact Nat.div_le_self _ _
theorem hadIdx_rep_of (w n h V : ℕ) (hw : 0 < w) (hn : n ≤ 2^40) (hh : n ≤ 2^h) (f : ℕ → ℕ)
    (hf : Fits w n f) (hV : V = packed w n f) :
    Rep w n (Pilot.Nodes.hadIdx w n V h) (fun L => (L : ℤ) * (f L : ℤ)) := by
  rw [hV]
  exact hadIdx_rep w n h hw hn hh f hf
def coefP (e : Bool) (t : Pilot.Nodes.OTerm) : ℕ := if e then t.ep else t.cp
def coefN (e : Bool) (t : Pilot.Nodes.OTerm) : ℕ := if e then t.en else t.cn
def mvF (n up dn : ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ := if L + dn < n ∧ up ≤ L + dn then f (L + dn - up) else 0
def comboL (n : ℕ) (e : Bool) : List Pilot.Nodes.OTerm → List (ℕ → ℕ) → ℕ → ℤ
  | t :: ts, f :: fs => fun L =>
    comboL n e ts fs L + ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n t.up t.dn f L : ℤ)
  | _, _ => fun _ => 0
def ySum (n Wb : ℕ) (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ)) (L : ℕ) : ℤ :=
  3 * ((Wb : ℤ) + L) * comboL n false ts fs L + comboL n true ts fs L
def pRun (n Wb : ℕ) (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ)) (m : ℕ) : ℤ :=
  ∑ L ∈ range m, ySum n Wb ts fs L
theorem mvF_fits {w n : ℕ} (up dn : ℕ) {f : ℕ → ℕ} (hf : Fits w n f) : Fits w n (mvF n up dn f) := by
  intro i _
  unfold mvF
  split
  · next hc => exact hf _ (by have := hc.1; omega)
  · exact Nat.two_pow_pos w
theorem combo_cons (w Mn : ℕ) (e : Bool) (t : Pilot.Nodes.OTerm) (ts : List Pilot.Nodes.OTerm) (x : ℕ)
    (xs : List ℕ) :
    Pilot.Nodes.combo w Mn e (t :: ts) (x :: xs) =
      (Pilot.Nodes.combo w Mn e ts xs +
        Pilot.Nodes.smulZ Mn (coefP e t) (coefN e t) (Pilot.Nodes.mv w Mn t.up t.dn x)) &&& Mn :=
  rfl
theorem combo_rep (w n : ℕ) (e : Bool) : ∀ (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ)),
    (∀ t ∈ ts, t.dn ≤ n) → (∀ f ∈ fs, Fits w n f) →
    Rep w n (Pilot.Nodes.combo w (Pilot.lowMask (w*n)) e ts (fs.map (packed w n))) (comboL n e ts fs)
  | [], _, _, _ => rep_zero w n
  | _ :: _, [], _, _ => rep_zero w n
  | t :: ts, f :: fs, hd, hf => by
    have ih := combo_rep w n e ts fs (fun s hs => hd s (by simp [hs])) (fun g hg => hf g (by simp [hg]))
    have hf0 : Fits w n f := hf f (by simp)
    have hm : Pilot.Nodes.mv w (Pilot.lowMask (w*n)) t.up t.dn (packed w n f) =
        packed w n (mvF n t.up t.dn f) :=
      mv_packed w n t.up t.dn (hd t (by simp)) f hf0
    have hfit : Fits w n (mvF n t.up t.dn f) := mvF_fits t.up t.dn hf0
    have hle : packed w n (mvF n t.up t.dn f) ≤ Pilot.lowMask (w*n) := by
      have h1 := packed_lt w n _ hfit
      have h2 := lm_succ (w*n)
      omega
    have hs := smulZ_rep (coefP e t) (coefN e t) hle (rep_packed w n (mvF n t.up t.dn f))
    rw [List.map_cons, combo_cons, hm]
    exact rep_congr (rep_lm (rep_add ih hs)) (fun L _ => rfl)
theorem two_pow_split {w : ℕ} (hw : 0 < w) : (2:ℤ)^w = 2^(w-1) + 2^(w-1) := by
  have hw' : w = (w-1) + 1 := by omega
  conv_lhs => rw [hw', pow_succ]
  ring
theorem shortSide_rep (w n h beta Wb Kp Kn : ℕ) (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ))
    (hw : 0 < w) (hn4 : 4 ≤ n) (hn : n ≤ 2^40) (hh : n ≤ 2^h)
    (hd : ∀ t ∈ ts, t.dn ≤ n) (hf : ∀ f ∈ fs, Fits w n f)
    (hGb : ∀ L < n, 0 ≤ comboL n false ts fs L + beta ∧ comboL n false ts fs L + beta < 2^w)
    (hP : ∀ m < n, -(2:ℤ)^(w-1) ≤ pRun n Wb ts fs m ∧ pRun n Wb ts fs m < 2^(w-1)) :
    Rep w (n-4) (Pilot.Nodes.shortSide w n h beta Wb Kp Kn ts (fs.map (packed w n)))
      (fun j => (Kp : ℤ) - Kn + pRun n Wb ts fs (j + 4)) := by
  have hM := lm_succ (w*n)
  have hG := combo_rep w n false ts fs hd hf
  have hE := combo_rep w n true ts fs hd hf
  have hGb1 := rep_congr (rep_add hG (rep_scal beta (ones_rep w n hw)))
    (v' := fun L => comboL n false ts fs L + beta) (fun L _ => by
      show comboL n false ts fs L + 1 * (beta : ℤ) = comboL n false ts fs L + beta
      rw [one_mul])
  have hGbd := decode_nat w n _ _ hGb hGb1
  have hH0 := hadIdx_rep_of w n h _ hw hn hh _ (toNat_fits hGb) hGbd
  have hH1 := rep_congr hH0 (v' := fun L => (L : ℤ) * (comboL n false ts fs L + beta)) (fun L hL => by
      show (L : ℤ) * (((comboL n false ts fs L + beta).toNat : ℕ) : ℤ) =
        (L : ℤ) * (comboL n false ts fs L + beta)
      rw [Int.toNat_of_nonneg (hGb L hL).1])
  have hR := rep_lm (rep_scal beta (ramp_rep w n hw))
  have hRlt : (Pilot.Nodes.ramp w n (Pilot.lowMask (w*n)) * beta) &&& Pilot.lowMask (w*n) <
      Pilot.lowMask (w*n) + 1 := Nat.lt_succ_of_le (lm_le _ _)
  have hH2 := rep_lm (rep_subp hM hRlt hH1 hR)
  have hH := rep_congr hH2 (v' := fun L => (L : ℤ) * comboL n false ts fs L) (fun L _ => by
      show (L : ℤ) * (comboL n false ts fs L + beta) - (L : ℤ) * (beta : ℤ) = (L : ℤ) * comboL n false ts fs L
      ring)
  have hY0 := rep_lm (rep_add (rep_add (rep_scal (3 * Wb) hG) (rep_scal 3 hH)) hE)
  have hY := rep_congr hY0 (v' := ySum n Wb ts fs) (fun L _ => by
      show comboL n false ts fs L * ((3 * Wb : ℕ) : ℤ) + (L : ℤ) * comboL n false ts fs L * ((3 : ℕ) : ℤ) +
        comboL n true ts fs L = ySum n Wb ts fs L
      unfold ySum
      push_cast <;> ring)
  have hPr := run_rep w n _ hw hY
  have hQ1 := rep_congr (rep_add hPr (rep_scal (2^(w-1)) (ones_rep w n hw)))
    (v' := fun m => pRun n Wb ts fs m + 2^(w-1)) (fun m _ => by
      show pRun n Wb ts fs m + 1 * (((2^(w-1) : ℕ)) : ℤ) = pRun n Wb ts fs m + 2^(w-1)
      push_cast <;> ring)
  have e2 := two_pow_split hw
  have hQv : ∀ m < n, 0 ≤ pRun n Wb ts fs m + 2^(w-1) ∧ pRun n Wb ts fs m + 2^(w-1) < (2:ℤ)^w := by
    intro m hm
    have h1 := hP m hm
    rw [e2]
    constructor
    · linarith [h1.1]
    · linarith [h1.2]
  have hcut := cut_rep w n _ hn4 _ hQv hQ1
  have hK := rep_scal Kp (ones_rep w (n-4) hw)
  have hS := smulZ_rep 0 (Kn + 2^(w-1)) (ones_le_lm w (n-4)) (ones_rep w (n-4) hw)
  have hF := rep_lm (rep_add (rep_add hcut hK) hS)
  simp only [Pilot.Nodes.shortSide, ChainUW.natStrict_eq, Nat.one_shiftLeft]
  exact rep_congr hF (fun j _ => by
    show pRun n Wb ts fs (j + 4) + 2^(w-1) + 1 * (Kp : ℤ) + (((0 : ℕ) : ℤ) - ((Kn + 2^(w-1) : ℕ) : ℤ)) * 1 =
      (Kp : ℤ) - Kn + pRun n Wb ts fs (j + 4)
    push_cast <;> ring)
theorem shortSide_le (w n h beta Wb Kp Kn : ℕ) (ts : List Pilot.Nodes.OTerm) (wins : List ℕ) :
    Pilot.Nodes.shortSide w n h beta Wb Kp Kn ts wins ≤ Pilot.lowMask (w*(n-4)) := by
  simp only [Pilot.Nodes.shortSide, ChainUW.natStrict_eq]
  exact lm_le _ _
theorem shortSide_decode (w n h beta Wb Kp Kn : ℕ) (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ))
    (hw : 0 < w) (hn4 : 4 ≤ n) (hn : n ≤ 2^40) (hh : n ≤ 2^h)
    (hd : ∀ t ∈ ts, t.dn ≤ n) (hf : ∀ f ∈ fs, Fits w n f)
    (hGb : ∀ L < n, 0 ≤ comboL n false ts fs L + beta ∧ comboL n false ts fs L + beta < 2^w)
    (hP : ∀ m < n, -(2:ℤ)^(w-1) ≤ pRun n Wb ts fs m ∧ pRun n Wb ts fs m < 2^(w-1))
    (hT : ∀ j < n - 4, 0 ≤ (Kp : ℤ) - Kn + pRun n Wb ts fs (j + 4) ∧
      (Kp : ℤ) - Kn + pRun n Wb ts fs (j + 4) < 2^w) :
    Pilot.Nodes.shortSide w n h beta Wb Kp Kn ts (fs.map (packed w n)) =
      packed w (n-4) (fun j => ((Kp : ℤ) - Kn + pRun n Wb ts fs (j + 4)).toNat) :=
  decode_le w (n-4) _ _ hT (shortSide_rep w n h beta Wb Kp Kn ts fs hw hn4 hn hh hd hf hGb hP)
    (shortSide_le w n h beta Wb Kp Kn ts _)
end CutSound.PagesShort
end
end
section
noncomputable section
namespace CutSound.PagesSpread
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord
theorem spread_zero (w1 w2 V : ℕ) : Pilot.Nodes.spread w1 w2 0 V = V := rfl
theorem spread_succ (w1 w2 d V : ℕ) :
    Pilot.Nodes.spread w1 w2 (d + 1) V =
      Pilot.Nodes.spread w1 w2 d (V &&& Pilot.lowMask (w1 * (1 <<< d))) +
        (Pilot.Nodes.spread w1 w2 d (V >>> (w1 * (1 <<< d))) <<< (w2 * (1 <<< d))) := by
  show Pilot.natStrict _ _ = _
  rw [ChainUW.natStrict_eq, ChainUW.natStrict_eq]
theorem packed_one (w : ℕ) (f : ℕ → ℕ) : packed w (2^0) f = f 0 := by
  simp [packed, word]
theorem spread_packed (w1 w2 : ℕ) : ∀ (d : ℕ) (f : ℕ → ℕ), Fits w1 (2^d) f →
    Pilot.Nodes.spread w1 w2 d (packed w1 (2^d) f) = packed w2 (2^d) f
  | 0, f, _ => by
    rw [spread_zero, packed_one, packed_one]
  | d+1, f, hf => by
    have e2 : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; ring
    have hfl : Fits w1 (2^d) f := fun i hi => hf i (by rw [e2]; omega)
    have hfh : Fits w1 (2^d) (fun j => f (2^d + j)) := fun j hj => hf _ (by rw [e2]; omega)
    have hlo : packed w1 (2^(d+1)) f &&& Pilot.lowMask (w1 * (1 <<< d)) = packed w1 (2^d) f := by
      rw [Nat.one_shiftLeft, e2]
      exact mask_packed w1 (2^d) (2^d) f hfl
    have hhi : packed w1 (2^(d+1)) f >>> (w1 * (1 <<< d)) = packed w1 (2^d) (fun j => f (2^d + j)) := by
      rw [Nat.one_shiftLeft, e2]
      exact shr_packed w1 (2^d) (2^d) f hfl
    rw [spread_succ, hlo, hhi, spread_packed w1 w2 d f hfl, spread_packed w1 w2 d _ hfh, Nat.one_shiftLeft,
      Nat.shiftLeft_eq, e2]
    unfold packed
    rw [word_split, ← pow_mul]
    ring
end CutSound.PagesSpread
end
end
section
noncomputable section
namespace CutSound.PagesClass
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
theorem classW_rep (w n T Z A1 B1 A2 B2 p3 q3 pa qa pb qb pc qc pd qd bp bq : ℕ) (hw : 0 < w)
    {t z a1 b1 a2 b2 : ℕ → ℤ}
    (hT : Rep w n T t) (hZ : Rep w n Z z) (hA1 : Rep w n A1 a1) (hB1 : Rep w n B1 b1) (hA2 : Rep w n A2 a2)
    (hB2 : Rep w n B2 b2) (lZ : Z ≤ Pilot.lowMask (w*n)) (lA1 : A1 ≤ Pilot.lowMask (w*n))
    (lB1 : B1 ≤ Pilot.lowMask (w*n)) (lA2 : A2 ≤ Pilot.lowMask (w*n)) (lB2 : B2 ≤ Pilot.lowMask (w*n)) :
    Rep w n (Pilot.Nodes.classW w n (Pilot.lowMask (w*n)) T Z A1 B1 A2 B2 p3 q3 pa qa pb qb pc qc pd qd bp bq)
      (fun L => t L + ((p3 : ℤ) - q3) * z L + ((pa : ℤ) - qa) * a1 L + ((pb : ℤ) - qb) * b1 L +
        ((pc : ℤ) - qc) * a2 L + ((pd : ℤ) - qd) * b2 L + ((bp : ℤ) - bq)) := by
  unfold Pilot.Nodes.classW
  apply rep_lm
  have h := rep_add (rep_add (rep_add (rep_add (rep_add (rep_add hT (smulZ_rep p3 q3 lZ hZ))
    (smulZ_rep pa qa lA1 hA1)) (smulZ_rep pb qb lB1 hB1)) (smulZ_rep pc qc lA2 hA2)) (smulZ_rep pd qd lB2 hB2))
    (smulZ_rep bp bq (ones_le_lm w n) (ones_rep w n hw))
  exact rep_congr h (fun L _ => by ring)
theorem packed_le_lm {w n : ℕ} {f : ℕ → ℕ} (hf : Fits w n f) : packed w n f ≤ Pilot.lowMask (w*n) := by
  have h1 := packed_lt w n f hf
  have h2 := lm_succ (w*n)
  omega
end CutSound.PagesClass
end
end
section
noncomputable section
namespace CutSound.PagesU1
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
theorem fld_eq (wd i X : ℕ) : Pilot.NodesU.fld wd i X = laneE wd i X := rfl
theorem fld_packed {wd n : ℕ} {f : ℕ → ℕ} (hf : Fits wd n f) {i : ℕ} (hi : i < n) :
    Pilot.NodesU.fld wd i (packed wd n f) = f i := by
  rw [fld_eq]
  exact laneE_word wd n f hf hi
theorem lane_lt (w i X : ℕ) : laneE w i X < 2^w := by
  have h1 : (X >>> (w*i)) &&& lowMask w ≤ lowMask w := Nat.and_le_right
  have h2 := lowMask_eq w
  have h3 := Nat.two_pow_pos w
  show (X >>> (w*i)) &&& lowMask w < 2^w
  omega
theorem catW_nil (wd : ℕ) : Pilot.NodesU.catW wd [] = 0 := rfl
theorem catW_cons (wd x : ℕ) (xs : List ℕ) :
    Pilot.NodesU.catW wd (x :: xs) = x + (Pilot.NodesU.catW wd xs <<< wd) := rfl
theorem catW_packed (wd : ℕ) : ∀ xs : List ℕ,
    Pilot.NodesU.catW wd xs = packed wd xs.length (fun i => xs.getD i 0)
  | [] => by simp [Pilot.NodesU.catW, packed, word]
  | x :: xs => by
    rw [catW_cons, catW_packed wd xs, Nat.shiftLeft_eq]
    simp only [packed, word, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, pow_succ, pow_zero, Nat.mul_one, Finset.sum_mul, Nat.mul_assoc]
    ring
theorem getD_lt {B : ℕ} : ∀ (xs : List ℕ), (∀ x ∈ xs, x < B) → ∀ i < xs.length, xs.getD i 0 < B
  | [], _, i, hi => by simp at hi
  | x :: xs, h, 0, _ => by
    rw [List.getD_cons_zero]
    exact h x (by simp)
  | x :: xs, h, i+1, hi => by
    rw [List.getD_cons_succ]
    exact getD_lt xs (fun y hy => h y (by simp [hy])) i (by simp only [List.length_cons] at hi; omega)
theorem fld_catW {wd : ℕ} {xs : List ℕ} (hx : ∀ x ∈ xs, x < 2^wd) {i : ℕ} (hi : i < xs.length) :
    Pilot.NodesU.fld wd i (Pilot.NodesU.catW wd xs) = xs.getD i 0 := by
  rw [catW_packed]
  exact fld_packed (fun j hj => getD_lt xs hx j hj) hi
theorem add_shl_lt {A B x y : ℕ} (hx : x < 2^A) (hy : y < 2^B) : x + (y <<< A) < 2^(A+B) := by
  rw [Nat.shiftLeft_eq, pow_add]
  have h1 : y + 1 ≤ 2^B := hy
  have h2 : (y + 1) * 2^A ≤ 2^B * 2^A := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  rw [Nat.mul_comm (2^A) (2^B)]
  omega
theorem shr_add_shl {A x y : ℕ} (hx : x < 2^A) : (x + (y <<< A)) >>> A = y := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos A),
    Nat.div_eq_of_lt hx, Nat.zero_add]
theorem lmod_add_mul_right (a b n : ℕ) : Nat.mod (a + b * n) n = Nat.mod a n := Nat.add_mul_mod_self_right a b n
theorem cut_link (w s n V : ℕ) : Pilot.NodesU.cut w s n V = Word.cut w n s V := rfl
theorem cut_packed {w m : ℕ} {f : ℕ → ℕ} (hf : Fits w m f) {s n : ℕ} (h : s + n ≤ m) :
    Pilot.NodesU.cut w s n (packed w m f) = packed w n (fun L => f (s + L)) := by
  rw [cut_link]
  exact cut_eq f hf h
theorem cut_lt (w s n V : ℕ) : Pilot.NodesU.cut w s n V < 2^(w*n) := by
  have h1 : Pilot.NodesU.cut w s n V ≤ Pilot.lowMask (w*n) := lm_le (V >>> (w*s)) (w*n)
  have h2 := lm_succ (w*n)
  omega
theorem cut_add_shl {w s n N : ℕ} (x y : ℕ) (h : s + n ≤ N) :
    Pilot.NodesU.cut w s n (x + (y <<< (w*N))) = Pilot.NodesU.cut w s n x := by
  unfold Pilot.NodesU.cut
  rw [plm, and_lowMask, and_lowMask, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e : w*N = w*s + (w*n + w*(N - s - n)) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    omega
  have e2 : x + y * 2^(w*N) = x + (y * 2^(w*(N - s - n)) * 2^(w*n)) * 2^(w*s) := by
    rw [e, pow_add, pow_add]
    ring
  rw [e2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  exact lmod_add_mul_right _ _ _
theorem cut_cut_packed {w m : ℕ} {f : ℕ → ℕ} (hf : Fits w m f) {c nW gb n : ℕ} (hc : c + nW ≤ m)
    (hg : gb + n ≤ nW) :
    Pilot.NodesU.cut w gb n (Pilot.NodesU.cut w c nW (packed w m f)) = packed w n (fun L => f (c + (gb + L))) := by
  rw [cut_packed hf hc]
  exact cut_packed (fun i hi => hf (c + i) (by omega)) hg
theorem packTree_link (w : ℕ) (f : ℕ → ℕ) : ∀ d base : ℕ, Pilot.packTree w f d base = Word.packTree w f d base
  | 0, _ => rfl
  | d+1, base => by
    simp only [Pilot.packTree, Word.packTree, packTree_link w f d]
theorem fld_packTree {wd d : ℕ} {F : ℕ → ℕ} (hF : ∀ i < 2^d, F i < 2^wd) {i : ℕ} (hi : i < 2^d) :
    Pilot.NodesU.fld wd i (Pilot.packTree wd F d 0) = F i := by
  rw [packTree_link, packTree_eq]
  simp only [Nat.zero_add]
  exact fld_packed hF hi
theorem subW_rep {w n a b : ℕ} {u v : ℕ → ℤ} (ha : Rep w n a u) (hb : Rep w n b v) :
    Rep w n (Pilot.NodesU.subW w n a b) (fun j => u j - v j) := by
  unfold Pilot.NodesU.subW
  apply rep_lm
  have h1 := lm_le b (w*n)
  have h2 := lm_succ (w*n)
  exact rep_subp h2 (by omega) (rep_lm ha) (rep_lm hb)
theorem half_lt {w : ℕ} (hw : 0 < w) : 2^(w-1) < 2^w := by
  have e : 2^w = 2^(w-1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have := Nat.two_pow_pos (w-1)
  omega
theorem word_lanes {w n V : ℕ} (hw : 0 < w) (hV : V < 2^(w*n)) :
    V = packed w n (fun j => laneE w j V) := by
  apply word_eq_of_testBit hw _ (fun i _ => lane_lt w i V)
  · intro i _ j hj
    show V.testBit (w * i + j) = ((V >>> (w*i)) &&& lowMask w).testBit j
    rw [Nat.testBit_and, Nat.testBit_shiftRight, lowMask_eq, Nat.testBit_two_pow_sub_one]
    simp [hj]
  · intro t ht
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) ht))
theorem lt_of_and_zero {x w e : ℕ} (hew : e ≤ w) (hx : x < 2^w) (h : x &&& (2^w - 2^e) = 0) : x < 2^e := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  by_cases hbw : b < w
  · have e1 : 2^w - 2^e = (2^(w-e) - 1) <<< e := by
      rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← pow_add, Nat.sub_add_cancel hew]
    have hlt : b - e < w - e := by omega
    have h2 : (x &&& (2^w - 2^e)).testBit b = (0:ℕ).testBit b := by rw [h]
    rw [Nat.testBit_and, e1, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.zero_testBit] at h2
    simpa [hb, hlt] using h2
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem lanesBelow_spec {w n e V : ℕ} (hw : 0 < w) (hew : e ≤ w)
    (h : Pilot.NodesU.lanesBelow w n e V = true) :
    V = packed w n (fun j => laneE w j V) ∧ ∀ j < n, laneE w j V < 2^e := by
  unfold Pilot.NodesU.lanesBelow at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hV : V < 2^(w*n) := by
    by_contra hc
    have h3 : 0 < V / 2^(w*n) := Nat.div_pos (by omega) (Nat.two_pow_pos _)
    rw [Nat.shiftRight_eq_div_pow] at h1
    omega
  have hP := word_lanes (n := n) hw hV
  refine ⟨hP, ?_⟩
  intro j hj
  have hpe : 2^e ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hew
  have h1e : 1 ≤ 2^e := Nat.one_le_two_pow
  have hm : Pilot.ones w n * (Pilot.lowMask w - Pilot.lowMask e) = packed w n (fun _ => 2^w - 2^e) := by
    have hc : Pilot.lowMask w - Pilot.lowMask e = 2^w - 2^e := by
      rw [plm, plm, lowMask_eq, lowMask_eq]
      omega
    rw [hc, pones]
    exact constant_eq w n _ hw
  have hMf : Fits w n (fun _ => 2^w - 2^e) := fun i _ => by
    show 2^w - 2^e < 2^w
    omega
  have hLf : Fits w n (fun j => laneE w j V) := fun i _ => lane_lt w i V
  have h3 : packed w n (fun j => laneE w j V) &&& packed w n (fun _ => 2^w - 2^e) = 0 := by
    rw [← hP, ← hm]
    exact h2
  rw [word_and hw _ _ hLf hMf] at h3
  have hF : Fits w n (fun i => laneE w i V &&& (2^w - 2^e)) :=
    fun i _ => lt_of_le_of_lt Nat.and_le_left (lane_lt w i V)
  have h4 := laneE_word w n (fun i => laneE w i V &&& (2^w - 2^e)) hF hj
  rw [show packed w n (fun i => laneE w i V &&& (2^w - 2^e)) = 0 from h3] at h4
  have h5 : laneE w j 0 = 0 := by simp [laneE]
  rw [h5] at h4
  exact lt_of_and_zero hew (lane_lt w j V) h4.symm
theorem lanesNonneg_spec {w n s : ℕ} {v : ℕ → ℤ} (hw : 0 < w) (hr : Rep w n s v)
    (hv : ∀ j < n, -(2:ℤ)^(w-1) ≤ v j ∧ v j < 2^(w-1)) (h : Pilot.Nodes.lanesNonneg w n s = true) :
    ∀ j < n, 0 ≤ v j := by
  unfold Pilot.Nodes.lanesNonneg at h
  simp only [beq_iff_eq] at h
  have hb : Pilot.ones w n * (1 <<< (w - 1)) = packed w n (fun _ => 2^(w-1)) := by
    rw [Nat.one_shiftLeft, pones]
    exact constant_eq w n _ hw
  rw [hb] at h
  have hw2 : (2:ℤ)^w = 2^(w-1) + 2^(w-1) := two_pow_split hw
  have hr2 : Rep w n (s + packed w n (fun _ => 2^(w-1))) (fun j => v j + 2^(w-1)) := by
    apply rep_congr (rep_add hr (rep_packed w n (fun _ => 2^(w-1))))
    intro L _
    push_cast <;> ring
  have hu : ∀ j < n, 0 ≤ v j + 2^(w-1) ∧ v j + 2^(w-1) < 2^w := by
    intro j hj
    have := hv j hj
    constructor <;> linarith
  rw [decode_nat w n _ _ hu hr2] at h
  have hU : Fits w n (fun j => (v j + 2^(w-1)).toNat) := toNat_fits hu
  have hB : Fits w n (fun _ => 2^(w-1)) := fun _ _ => half_lt hw
  rw [word_and hw _ _ hU hB] at h
  intro j hj
  have hF : Fits w n (fun i => (v i + 2^(w-1)).toNat &&& 2^(w-1)) :=
    fun i _ => lt_of_le_of_lt Nat.and_le_right (half_lt hw)
  have e1 := laneE_word w n (fun i => (v i + 2^(w-1)).toNat &&& 2^(w-1)) hF hj
  have e2 := laneE_word w n (fun _ => 2^(w-1)) hB hj
  have h' : packed w n (fun i => (v i + 2^(w-1)).toNat &&& 2^(w-1)) = packed w n (fun _ => 2^(w-1)) := h
  rw [h', e2] at e1
  have e4 : ((v j + 2^(w-1)).toNat).testBit (w-1) = true := by
    have h6 := congrArg (fun z => Nat.testBit z (w-1)) e1
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at h6
    first | exact h6.symm | exact h6
  have e5 : 2^(w-1) ≤ (v j + 2^(w-1)).toNat := Nat.ge_two_pow_of_testBit e4
  have e6 : (((v j + 2^(w-1)).toNat : ℕ) : ℤ) = v j + 2^(w-1) := Int.toNat_of_nonneg (hu j hj).1
  have e7 : ((2^(w-1) : ℕ) : ℤ) ≤ (((v j + 2^(w-1)).toNat : ℕ) : ℤ) := by exact_mod_cast e5
  rw [e6] at e7
  push_cast at e7
  linarith
end CutSound.PagesU1
end
end
section
noncomputable section
namespace CutSound.PagesU1b
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesU1
theorem pow_modsq (m : ℕ) : ∀ i : ℕ, Nat.ModEq (m*m) ((m+1)^i) (1 + i*m)
  | 0 => by simp [Nat.ModEq]
  | i+1 => by
    have ih := pow_modsq m i
    have e : (1 + i*m) * (m+1) = (1 + (i+1)*m) + i * (m*m) := by ring
    have h2 : Nat.ModEq (m*m) ((1 + i*m) * (m+1)) (1 + (i+1)*m) := by
      unfold Nat.ModEq
      rw [e]
      exact Nat.add_mul_mod_self_right _ _ _
    rw [pow_succ]
    exact (ih.mul_right (m+1)).trans h2
theorem lsum_mod (s : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) :
    Nat.mod (∑ i ∈ s, f i) n = Nat.mod (∑ i ∈ s, Nat.mod (f i) n) n := Finset.sum_nat_mod s n f
theorem word_modsq (m n : ℕ) (f : ℕ → ℕ) :
    Nat.mod (word (m+1) n f) (m*m) = Nat.mod (∑ i ∈ range n, f i + m * ∑ i ∈ range n, i * f i) (m*m) := by
  have e : ∑ i ∈ range n, f i + m * ∑ i ∈ range n, i * f i = ∑ i ∈ range n, f i * (1 + i*m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  unfold word
  rw [lsum_mod, lsum_mod (range n) (m*m) (fun i => f i * (1 + i*m))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (pow_modsq m i).mul_left (f i)
theorem two_le_pow {w : ℕ} (hw : 0 < w) : 2 ≤ 2^w := by
  calc 2 = 2^1 := by norm_num
    _ ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
theorem foldPair_packed {w n : ℕ} (hw : 0 < w) (f : ℕ → ℕ)
    (h0 : ∑ i ∈ range n, f i < 2^w - 1) (h1 : ∑ i ∈ range n, i * f i < 2^w - 1) :
    Pilot.NodesU.foldPair w (packed w n f) = ∑ i ∈ range n, f i + ((∑ i ∈ range n, i * f i) <<< 128) := by
  have h2 := two_le_pow hw
  obtain ⟨m, hm⟩ : ∃ m, 2^w = m + 1 := ⟨2^w - 1, by omega⟩
  have hm' : (1 <<< w) - 1 = m := by
    rw [Nat.one_shiftLeft]
    omega
  have hm0 : 0 < m := by omega
  have h0' : ∑ i ∈ range n, f i < m := by omega
  have h1' : ∑ i ∈ range n, i * f i < m := by omega
  have hp : packed w n f = word (m+1) n f := by
    show word (2^w) n f = word (m+1) n f
    rw [hm]
  have hlt : ∑ i ∈ range n, f i + m * ∑ i ∈ range n, i * f i < m * m := by
    have h3 : m * (∑ i ∈ range n, i * f i + 1) ≤ m * m := Nat.mul_le_mul_left m h1'
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  have hx : Nat.mod (packed w n f) (m*m) = ∑ i ∈ range n, f i + m * ∑ i ∈ range n, i * f i := by
    rw [hp, word_modsq, lmod_of_lt hlt]
  simp only [Pilot.NodesU.foldPair, ChainUW.natStrict_eq, hm']
  rw [hx, lmod_add_mul, lmod_of_lt h0', Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt h0', Nat.zero_add]
theorem foldPair_lt (w x : ℕ) (hw : 0 < w) (hw128 : w ≤ 128) : Pilot.NodesU.foldPair w x < 2^256 := by
  have h2 := two_le_pow hw
  obtain ⟨m, hm⟩ : ∃ m, 2^w = m + 1 := ⟨2^w - 1, by omega⟩
  have hm' : (1 <<< w) - 1 = m := by
    rw [Nat.one_shiftLeft]
    omega
  have hm0 : 0 < m := by omega
  have hmb : m < 2^128 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw128
    omega
  simp only [Pilot.NodesU.foldPair, ChainUW.natStrict_eq, hm']
  have hr : Nat.mod x (m*m) < m*m := Nat.mod_lt _ (Nat.mul_pos hm0 hm0)
  have hq : Nat.mod x (m*m) / m < m := Nat.div_lt_of_lt_mul hr
  have hs : Nat.mod (Nat.mod x (m*m)) m < m := Nat.mod_lt _ hm0
  calc _ < 2^(128 + 128) := add_shl_lt (by omega) (by omega)
    _ = 2^256 := by norm_num
theorem phase_packed {w N : ℕ} (hw : 0 < w) (g : ℕ → ℕ) (hg : Fits w N g) (p mp : ℕ) :
    Pilot.NodesU.phase w p mp (packed w N g) =
      packed (3*w) mp (fun t => if 3*t + p < N then g (3*t+p) else 0) := by
  unfold Pilot.NodesU.phase
  have hw3 : 0 < 3*w := by omega
  have hm : Pilot.ones (3*w) mp * Pilot.lowMask w = packed (3*w) mp (fun _ => 2^w - 1) := by
    rw [pones, plm, lowMask_eq]
    exact constant_eq _ _ _ hw3
  rw [hm]
  have hpw : 2^w ≤ 2^(3*w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmfit : Fits (3*w) mp (fun _ => 2^w - 1) := fun _ _ => by
    show 2^w - 1 < 2^(3*w)
    have := Nat.two_pow_pos w
    omega
  have hfit : Fits (3*w) mp (fun t => if 3*t + p < N then g (3*t+p) else 0) := by
    intro t _
    show (if 3*t + p < N then g (3*t+p) else 0) < 2^(3*w)
    split
    · next hc => exact lt_of_lt_of_le (hg _ hc) hpw
    · exact Nat.two_pow_pos _
  apply word_eq_of_testBit hw3 _ hfit
  · intro t ht j hj
    show ((packed w N g >>> (w*p)) &&& packed (3*w) mp (fun _ => 2^w - 1)).testBit (3*w*t + j) =
      (if 3*t + p < N then g (3*t+p) else 0).testBit j
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hmfit ht hj, Nat.testBit_two_pow_sub_one]
    by_cases hjw : j < w
    · have e : w*p + (3*w*t + j) = w*(3*t+p) + j := by ring
      rw [e]
      by_cases hc : 3*t + p < N
      · rw [word_testBit g hg hc hjw, if_pos hc] <;> simp [hjw]
      · have hle : w*N ≤ w*(3*t+p) + j :=
          le_trans (Nat.mul_le_mul_left w (by omega)) (Nat.le_add_right _ _)
        rw [high_bit g hg hle, if_neg hc, Nat.zero_testBit] <;> simp
    · have hv : (if 3*t + p < N then g (3*t+p) else 0) < 2^j := by
        split
        · next hc => exact lt_of_lt_of_le (hg _ hc) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · exact Nat.two_pow_pos _
      rw [Nat.testBit_lt_two_pow hv] <;> simp [hjw]
  · intro b hb
    rw [Nat.testBit_and, high_bit _ hmfit hb, Bool.and_false]
theorem six_of {p n g : ℕ} (hl : Nat.ble n p = true) (hm : Nat.mod (p - n) 6 = 0) (hd : (p - n) / 6 = g) :
    p = n + 6 * g := by
  have hl' := Nat.le_of_ble_eq_true hl
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hm
  rw [hc, Nat.mul_div_cancel_left c (by norm_num)] at hd
  omega
theorem recon6_inv {beta x0n d3 a1 b1 a2 b2 g0 g1 g2 g3 g4 g5 : ℕ}
    (h : Pilot.ChainU.recon6 beta x0n d3 a1 b1 a2 b2 = ([g0, g1, g2, g3, g4, g5], true)) :
    x0n + d3 + 2 * a1 + 2 * a2 = b1 + b2 + 3 * beta + 6 * g0 ∧
    x0n + a1 + b1 + 2 * b2 = d3 + a2 + 2 * beta + 6 * g1 ∧
    x0n + d3 + 2 * b1 = a1 + a2 + b2 + 6 * g2 ∧
    x0n + b1 + 2 * a2 + beta = d3 + 2 * a1 + b2 + 6 * g3 ∧
    x0n + d3 + 2 * b2 = a1 + b1 + a2 + 6 * g4 ∧
    x0n + a1 + 4 * beta = d3 + 2 * b1 + a2 + b2 + 6 * g5 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Pilot.ChainU.recon6, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, List.cons.injEq, and_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  obtain ⟨d0, d1, d2, d3', d4, d5⟩ := h1
  obtain ⟨⟨l0, m0⟩, ⟨l1, m1⟩, ⟨l2, m2⟩, ⟨l3, m3⟩, ⟨l4, m4⟩, ⟨l5, m5⟩⟩ := h2
  exact ⟨six_of l0 m0 d0, six_of l1 m1 d1, six_of l2 m2 d2, six_of l3 m3 d3', six_of l4 m4 d4,
    six_of l5 m5 d5⟩
theorem sum_le_mul {n B : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ B) : ∑ i ∈ range n, f i ≤ n * B := by
  have h : ∀ i ∈ range n, f i ≤ B := fun i hi => hf i (Finset.mem_range.mp hi)
  have := Finset.sum_le_sum h
  simpa using this
theorem msum_le {n B : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ B) : ∑ i ∈ range n, i * f i ≤ n * (n * B) := by
  have h : ∀ i ∈ range n, i * f i ≤ n * B := fun i hi =>
    Nat.mul_le_mul (le_of_lt (Finset.mem_range.mp hi)) (hf i (Finset.mem_range.mp hi))
  have := Finset.sum_le_sum h
  simpa using this
end CutSound.PagesU1b
end
end
section
namespace CutSound.PWordCat
open Pilot.WordsP
def cval (u : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: r => a.2 * 2 ^ (u * a.1) + cval u r
theorem pairS_cons2 (u s1 x1 s2 x2 : ℕ) (r : List (ℕ × ℕ)) :
    pairS u ((s1, x1) :: (s2, x2) :: r) = (s1, x1 + (x2 <<< (u * (s2 - s1)))) :: pairS u r := rfl
theorem pairS_nil (u : ℕ) : pairS u [] = [] := rfl
theorem pairS_one (u s x : ℕ) : pairS u [(s, x)] = [(s, x)] := rfl
theorem pairS_len (u : ℕ) : ∀ l : List (ℕ × ℕ), (pairS u l).length = (l.length + 1) / 2
  | [] => by rw [pairS_nil]; rfl
  | [(s, x)] => by rw [pairS_one]; simp
  | (s1, x1) :: (s2, x2) :: r => by
    rw [pairS_cons2]
    have ih := pairS_len u r
    simp only [List.length_cons]
    rw [ih]
    omega
theorem fst_mem (u : ℕ) : ∀ (l : List (ℕ × ℕ)) (y : ℕ × ℕ), y ∈ pairS u l → ∃ z ∈ l, y.1 = z.1
  | [], y, hy => by
    rw [pairS_nil] at hy
    simp at hy
  | [(s, x)], y, hy => by
    rw [pairS_one] at hy
    exact ⟨y, hy, rfl⟩
  | (s1, x1) :: (s2, x2) :: r, y, hy => by
    rw [pairS_cons2, List.mem_cons] at hy
    rcases hy with hy | hy
    · subst hy
      exact ⟨(s1, x1), by simp, rfl⟩
    · obtain ⟨z, hz, e⟩ := fst_mem u r y hy
      exact ⟨z, by simp [hz], e⟩
theorem pw_pairS (u : ℕ) : ∀ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.1 ≤ b.1) →
    (pairS u l).Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => List.Pairwise.nil
  | [(s, x)], h => by
    rw [pairS_one]
    exact h
  | (s1, x1) :: (s2, x2) :: r, h => by
    have h1 := List.pairwise_cons.mp h
    have h2 := List.pairwise_cons.mp h1.2
    rw [pairS_cons2]
    refine List.Pairwise.cons ?_ (pw_pairS u r h2.2)
    intro y hy
    obtain ⟨z, hz, e⟩ := fst_mem u r y hy
    show s1 ≤ y.1
    rw [e]
    exact h1.1 z (by simp [hz])
theorem pairS_val (u : ℕ) : ∀ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.1 ≤ b.1) →
    cval u (pairS u l) = cval u l
  | [], _ => rfl
  | [(s, x)], _ => rfl
  | (s1, x1) :: (s2, x2) :: r, h => by
    have h1 := List.pairwise_cons.mp h
    have h2 := List.pairwise_cons.mp h1.2
    have h12 : s1 ≤ s2 := h1.1 (s2, x2) (by simp)
    rw [pairS_cons2]
    show (x1 + (x2 <<< (u * (s2 - s1)))) * 2 ^ (u * s1) + cval u (pairS u r) =
      x1 * 2 ^ (u * s1) + (x2 * 2 ^ (u * s2) + cval u r)
    rw [pairS_val u r h2.2, Nat.shiftLeft_eq]
    have e : u * s2 = u * (s2 - s1) + u * s1 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h12]
    rw [e, Nat.pow_add]
    ring
theorem one_val (u k s x : ℕ) : catS u k [(s, x)] = cval u [(s, x)] := by
  cases k with
  | zero =>
    cases s with
    | zero =>
      show x = x * 2 ^ (u * 0) + 0
      simp
    | succ s =>
      show x <<< (u * (s + 1)) = x * 2 ^ (u * (s + 1)) + 0
      simp [Nat.shiftLeft_eq]
  | succ k =>
    cases s with
    | zero =>
      show x = x * 2 ^ (u * 0) + 0
      simp
    | succ s =>
      show x <<< (u * (s + 1)) = x * 2 ^ (u * (s + 1)) + 0
      simp [Nat.shiftLeft_eq]
theorem catS_val (u : ℕ) : ∀ (k : ℕ) (l : List (ℕ × ℕ)), l.Pairwise (fun a b => a.1 ≤ b.1) →
    l.length ≤ 2 ^ k → catS u k l = cval u l := by
  intro k
  induction k with
  | zero =>
    intro l hp hl
    match l, hp, hl with
    | [], _, _ => rfl
    | [(s, x)], _, _ => exact one_val u 0 s x
    | _ :: _ :: _, _, hl =>
      simp only [List.length_cons, Nat.pow_zero] at hl
      omega
  | succ k ih =>
    intro l hp hl
    match l, hp, hl with
    | [], _, _ => rfl
    | [(s, x)], _, _ => exact one_val u (k + 1) s x
    | (s1, x1) :: (s2, x2) :: r, hp, hl =>
      have hl2 : (pairS u ((s1, x1) :: (s2, x2) :: r)).length ≤ 2 ^ k := by
        rw [pairS_len]
        simp only [List.length_cons] at hl ⊢
        rw [Nat.pow_succ] at hl
        omega
      show catS u k (pairS u ((s1, x1) :: (s2, x2) :: r)) = _
      rw [ih _ (pw_pairS u _ hp) hl2, pairS_val u _ hp]
end CutSound.PWordCat
end
section
namespace CutSound.EngineLink
open CutSound.Word CutSound.LayoutNat CutSound.ChainG CutSound.ChainT
theorem natStrict_eq {α : Type} (x : ℕ) (next : ℕ → α) : Pilot.natStrict x next = strict x next := rfl
theorem lowMask_eq (k : ℕ) : Pilot.lowMask k = lowMask k := rfl
theorem ones_eq (w n : ℕ) : Pilot.ones w n = ones w n := rfl
theorem patHi_eq (h w : ℕ) : Pilot.ChainH.patHi h w = patHi h w := rfl
theorem cm_eq (h w : ℕ) : Pilot.ChainH.cm h w = cm h w := rfl
theorem cT_eq (h w : ℕ) : Pilot.ChainH.cT h w = cT h w := rfl
theorem patChk_eq (h w b : ℕ) : Pilot.ChainH.patChk h w b = patChk h w b := rfl
theorem tchk_eq (TW thi t : ℕ) : Pilot.ChainH.tchk TW thi t = tchk TW thi t := rfl
theorem chainT_eq {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → List ℕ → α) :
    Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am k =
      ChainT.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am k := rfl
def cuSpec (cu : Pilot.ChainH.CU) : CU := ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩
theorem cstU_eq {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CU → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k =
      ChainG.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => k ⟨cu.one, cu.mh2, cu.mh3, cu.mh4, cu.mh5, cu.mh6, cu.mh7⟩) :=
  rfl
theorem chainG_eq {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α) :
    Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc k = ChainG.chainG h (cuSpec cu) w P0 Wc R1 R1cT AcT Amc k :=
  rfl
end CutSound.EngineLink
end
