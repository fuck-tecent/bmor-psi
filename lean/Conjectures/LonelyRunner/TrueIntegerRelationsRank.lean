import Mathlib
noncomputable section
namespace Aux
open scoped BigOperators
open Finset UnitAddTorus
abbrev R19 := Fin 19 -> ℝ
abbrev Q19 := Fin 19 -> ℚ
abbrev Z19 := Fin 19 -> ℤ
abbrev T19 := UnitAddTorus (Fin 19)
abbrev F19 := Fin 19
def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
lemma rAbsR (x : ℝ) : rho x = |x - round x| := by unfold rho; rw [abs_sub_round_eq_min]
lemma rNorm (x : ℝ) : rho x = ‖(x : AddCircle (1 : ℝ))‖ := by
 rw [AddCircle.norm_eq]; simp only [inv_one, one_mul, mul_one, rAbsR]
lemma rNn (x : ℝ) : 0 <= rho x := by rw [rAbsR]; exact abs_nonneg _
lemma rHalf (x : ℝ) : rho x <= 1 / 2 := by rw [rAbsR]; exact abs_sub_round x
lemma rAddI (x : ℝ) (n : ℤ) : rho (x + n) = rho x := by unfold rho; rw [Int.fract_add_intCast]
lemma rSubI (x : ℝ) (n : ℤ) : rho (x - n) = rho x := by simpa [sub_eq_add_neg] using rAddI x (-n)
lemma rNeg (x : ℝ) : rho (-x) = rho x := by rw [rNorm, rNorm]; rw [QuotientAddGroup.mk_neg, norm_neg]
lemma rMulA (t u : ℝ) : rho (t * |u|) = rho (t * u) := by
 rcases le_total 0 u with hu | hu
 · rw [abs_of_nonneg hu]
 · rw [abs_of_nonpos hu, mul_neg, rNeg]
lemma rLeA (x : ℝ) (m : ℤ) : rho x <= |x - m| := by rw [rAbsR]; exact round_le x m
lemma exIntR (x : ℝ) : ∃ m : ℤ, rho x = |x - m| := ⟨round x, rAbsR x⟩
lemma rLeIff {x δ : ℝ} : rho x <= δ <-> ∃ m : ℤ, |x - m| <= δ := by
 constructor
 · intro h; exact ⟨round x, by rw [← rAbsR]; exact h⟩
 · rintro ⟨m, hm⟩
   exact (rLeA x m).trans hm
lemma rAddL (x y : ℝ) : rho (x + y) <= rho x + rho y := by
 obtain ⟨m, hm⟩ := exIntR x; obtain ⟨n, hn⟩ := exIntR y
 calc rho (x + y) <= |(x + y) - ((m + n : ℤ) : ℝ)| := rLeA _ (m + n)
   _ = |(x - m) + (y - n)| := by push_cast; ring_nf
   _ <= |x - m| + |y - n| := abs_add_le _ _
   _ = rho x + rho y := by rw [hm, hn]
lemma rSubA (x y : ℝ) : rho x - rho (x - y) <= rho y := by
 have h := rAddL y (x - y); have hxy : y + (x - y) = x := by ring
 rw [hxy] at h; linarith
lemma rLe0 (x : ℝ) : rho x <= |x| := by simpa using rLeA x 0
lemma rSubAbs (x z : ℝ) : rho x - |z| <= rho (x + z) := by
 have h1 := rAddL (x + z) (-z); have h2 : (x + z) + (-z) = x := by ring
 rw [h2, rNeg] at h1; have h3 := rLe0 z; linarith
def zQ (h : Z19) : Q19 := fun i => (h i : ℚ)
def qR (q : Q19) : R19 := fun i => (q i : ℝ)
def zR (h : Z19) : R19 := fun i => (h i : ℝ)
lemma qRzQ (h : Z19) : qR (zQ h) = zR h := by ext i; simp [qR, zQ, zR]
def dQ (x y : Q19) : ℚ := ∑ i : F19, x i * y i
def nsQ (x : Q19) : ℚ := dQ x x
def dR (x y : R19) : ℝ := ∑ i : F19, x i * y i
def nsR (x : R19) : ℝ := dR x x
lemma dQc (x y : Q19) : dQ x y = dQ y x := by simp [dQ, mul_comm]
lemma dRc (x y : R19) : dR x y = dR y x := by simp [dR, mul_comm]
lemma dQal (x y z : Q19) : dQ (x + y) z = dQ x z + dQ y z := by simp [dQ, add_mul, sum_add_distrib]
lemma dQar (x y z : Q19) : dQ x (y + z) = dQ x y + dQ x z := by simp [dQ, mul_add, sum_add_distrib]
lemma dQsl (x y z : Q19) : dQ (x - y) z = dQ x z - dQ y z := by simp [dQ, sub_mul, sum_sub_distrib]
lemma dQsml (c : ℚ) (x y : Q19) : dQ (c • x) y = c * dQ x y := by simp [dQ, mul_assoc, mul_sum]
lemma dQsmr (c : ℚ) (x y : Q19) : dQ x (c • y) = c * dQ x y := by rw [dQc, dQsml, dQc]
lemma nsQsm (c : ℚ) (x : Q19) : nsQ (c • x) = c ^ 2 * nsQ x := by
 simp only [nsQ, dQsml, dQsmr]; ring
lemma dQsuml {ι : Type*} (s : Finset ι) (f : ι -> Q19) (y : Q19) : dQ (∑ j ∈ s, f j) y = ∑ j ∈ s, dQ (f j) y := by
 classical
 induction s using Finset.induction with
 | empty => simp [dQ]
 | insert a s ha ih =>
   rw [sum_insert ha, dQal, ih, sum_insert ha]
lemma dRal (x y z : R19) : dR (x + y) z = dR x z + dR y z := by simp [dR, add_mul, sum_add_distrib]
lemma dRar (x y z : R19) : dR x (y + z) = dR x y + dR x z := by simp [dR, mul_add, sum_add_distrib]
lemma dRsml (c : ℝ) (x y : R19) : dR (c • x) y = c * dR x y := by simp [dR, mul_assoc, mul_sum]
lemma dRsmr (c : ℝ) (x y : R19) : dR x (c • y) = c * dR x y := by rw [dRc, dRsml, dRc]
lemma nsRsm (c : ℝ) (x : R19) : nsR (c • x) = c ^ 2 * nsR x := by
 simp only [nsR, dRsml, dRsmr]; ring
lemma dRsuml {ι : Type*} (s : Finset ι) (f : ι -> R19) (y : R19) : dR (∑ j ∈ s, f j) y = ∑ j ∈ s, dR (f j) y := by
 classical
 induction s using Finset.induction with
 | empty => simp [dR]
 | insert a s ha ih =>
   rw [sum_insert ha, dRal, ih, sum_insert ha]
lemma dRsumr {ι : Type*} (s : Finset ι) (x : R19) (f : ι -> R19) : dR x (∑ j ∈ s, f j) = ∑ j ∈ s, dR x (f j) := by rw [dRc, dRsuml]; exact sum_congr rfl fun j _ => dRc _ _
lemma dRq (x y : Q19) : dR (qR x) (qR y) = (dQ x y : ℝ) := by simp [dR, dQ, qR]
lemma nsRq (x : Q19) : nsR (qR x) = (nsQ x : ℝ) := dRq x x
lemma nsQnn (x : Q19) : 0 <= nsQ x := by unfold nsQ dQ; exact sum_nonneg fun i _ => mul_self_nonneg (x i)
lemma nsQ0 (x : Q19) : nsQ x = 0 <-> x = 0 := by
 constructor
 · intro h; ext i
   have hi : x i * x i = 0 := by
     have hle := single_le_sum (f := fun j : F19 => x j * x j)
       (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
     exact le_antisymm (hle.trans h.le) (mul_self_nonneg (x i))
   exact mul_self_eq_zero.mp hi
 · rintro rfl; simp [nsQ, dQ]
lemma nsQp (x : Q19) : 0 < nsQ x <-> x ≠ 0 := by
 rw [lt_iff_le_and_ne, ne_comm]; constructor
 · intro h hx; exact h.2 ((nsQ0 x).mpr hx)
 · intro h; exact ⟨nsQnn x, fun h0 => h ((nsQ0 x).mp h0)⟩
lemma nsRnn (x : R19) : 0 <= nsR x := by unfold nsR dR; exact sum_nonneg fun i _ => mul_self_nonneg (x i)
lemma sqnsR (x : R19) (i : F19) : (x i) ^ 2 <= nsR x := by
 unfold nsR dR; rw [sq]; exact single_le_sum (f := fun j : F19 => x j * x j)
   (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
lemma nsQao {x y : Q19} (h : dQ x y = 0) : nsQ (x + y) = nsQ x + nsQ y := by unfold nsQ; rw [dQal, dQar, dQar, dQc y x, h]; ring
lemma nsQso {ι : Type*} (s : Finset ι) (f : ι -> Q19)
   (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b -> dQ (f a) (f b) = 0) : nsQ (∑ j ∈ s, f j) = ∑ j ∈ s, nsQ (f j) := by
 classical
 induction s using Finset.induction with
 | empty => simp [nsQ, dQ]
 | insert a s ha ih =>
   rw [sum_insert ha, sum_insert ha]
   have h0 : dQ (f a) (∑ j ∈ s, f j) = 0 := by
     rw [dQc, dQsuml]
     exact sum_eq_zero fun j hj => by
       rw [dQc]; exact horth a (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
   rw [nsQao h0, ih (fun x hx y hy hxy =>
     horth x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)]
lemma nsRao {x y : R19} (h : dR x y = 0) : nsR (x + y) = nsR x + nsR y := by unfold nsR; rw [dRal, dRar, dRar, dRc y x, h]; ring
lemma nsRso {ι : Type*} (s : Finset ι) (f : ι -> R19)
   (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b -> dR (f a) (f b) = 0) : nsR (∑ j ∈ s, f j) = ∑ j ∈ s, nsR (f j) := by
 classical
 induction s using Finset.induction with
 | empty => simp [nsR, dR]
 | insert a s ha ih =>
   rw [sum_insert ha, sum_insert ha]
   have h0 : dR (f a) (∑ j ∈ s, f j) = 0 := by
     rw [dRsumr]
     exact sum_eq_zero fun j hj =>
       horth a (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
   rw [nsRao h0, ih (fun x hx y hy hxy =>
     horth x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)]
def pQ {m : ℕ} (w : Fin m -> Q19) (x : Q19) : Q19 := x - ∑ j : Fin m, (dQ x (w j) / nsQ (w j)) • w j
lemma pQa {m : ℕ} (w : Fin m -> Q19) (x y : Q19) : pQ w (x + y) = pQ w x + pQ w y := by
 ext i; simp only [pQ, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dQal, add_div, add_mul, sum_add_distrib]; ring
lemma pQs {m : ℕ} (w : Fin m -> Q19) (x y : Q19) : pQ w (x - y) = pQ w x - pQ w y := by
 ext i; simp only [pQ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dQsl, sub_div, sub_mul, sum_sub_distrib]; ring
lemma pQsm {m : ℕ} (w : Fin m -> Q19) (c : ℚ) (x : Q19) : pQ w (c • x) = c • pQ w x := by
 ext i; simp only [pQ, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, dQsml, mul_div_assoc, mul_assoc, ← mul_sum]; ring
lemma dQpQ {m : ℕ} {w : Fin m -> Q19}
   (hne : ∀ j, w j ≠ 0) (horth : ∀ j k, j ≠ k -> dQ (w j) (w k) = 0)
   (x : Q19) (k : Fin m) : dQ (pQ w x) (w k) = 0 := by
 unfold pQ; rw [dQsl, dQsuml]; rw [sum_eq_single k]
 · rw [dQsml]; change dQ x (w k) - dQ x (w k) / nsQ (w k) * nsQ (w k) = 0
   have hk : nsQ (w k) ≠ 0 := (nsQp (w k)).mpr (hne k) |>.ne'; rw [div_mul_cancel₀ _ hk, sub_self]
 · intro j _ hjk; rw [dQsml, horth j k hjk, mul_zero]
 · intro hk; exact (hk (mem_univ k)).elim
lemma pQ0s {m : ℕ} {w : Fin m -> Q19}
   (hne : ∀ j, w j ≠ 0) (horth : ∀ j k, j ≠ k -> dQ (w j) (w k) = 0)
   (k : Fin m) : pQ w (w k) = 0 := by
 unfold pQ; rw [sum_eq_single k]
 · have hk : nsQ (w k) ≠ 0 := (nsQp (w k)).mpr (hne k) |>.ne'
   change w k - (nsQ (w k) / nsQ (w k)) • w k = 0; rw [div_self hk, one_smul, sub_self]
 · intro j _ hjk; rw [horth k j hjk.symm, zero_div, zero_smul]
 · intro hk; exact (hk (mem_univ k)).elim
lemma pQ0d (w : Fin 0 -> Q19) (x : Q19) : pQ w x = x := by simp [pQ]
lemma pQsn {m : ℕ} (w : Fin (m + 1) -> Q19) (x : Q19) : pQ w x = pQ (fun j : Fin m => w j.castSucc) x - (dQ x (w (Fin.last m)) / nsQ (w (Fin.last m))) • w (Fin.last m) := by unfold pQ; rw [Fin.sum_univ_castSucc]; abel
def inL (v : R19) (h : Z19) : Prop := dR (zR h) v = 0
lemma inL_zero (v : R19) : inL v 0 := by simp [inL, dR, zR]
lemma inL_add {v : R19} {h₁ h₂ : Z19}
   (h1 : inL v h₁) (h2 : inL v h₂) : inL v (h₁ + h₂) := by
 have hz : zR (h₁ + h₂) = zR h₁ + zR h₂ := by ext i; simp [zR]
 rw [inL, hz, dRal, h1, h2, add_zero]
lemma inL_sub {v : R19} {h₁ h₂ : Z19}
   (h1 : inL v h₁) (h2 : inL v h₂) : inL v (h₁ - h₂) := by
 have hz : zR (h₁ - h₂) = zR h₁ + (-1 : ℝ) • zR h₂ := by ext i; simp [zR, sub_eq_add_neg]
 rw [inL, hz, dRal, dRsml, h1, h2]; ring
lemma inL_zsmul {v : R19} (c : ℤ) {h : Z19} (hh : inL v h) : inL v (c • h) := by
 have hz : zR (c • h) = (c : ℝ) • zR h := by ext i; simp [zR]
 rw [inL, hz, dRsml, hh, mul_zero]
lemma mulRatInt {Q : ℕ} {q : ℚ} (hd : q.den ∣ Q) : ∃ z : ℤ, (Q : ℚ) * q = (z : ℚ) := by
 obtain ⟨c, hc⟩ := hd
 refine ⟨(c : ℤ) * q.num, ?_⟩
 have hq : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
 rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ) (c : ℚ), mul_assoc, hq]; push_cast; ring
lemma exCDf {ι : Type*} [Fintype ι] (f : ι -> ℚ) : ∃ Q : ℕ, 0 < Q ∧ ∀ a : ι, ∃ z : ℤ, (Q : ℚ) * f a = (z : ℚ) := by
 classical
 refine ⟨∏ a : ι, (f a).den, prod_pos fun a _ => (f a).pos, fun a => mulRatInt (dvd_prod_of_mem (fun b => (f b).den) (mem_univ a))⟩
lemma exCDp {m : ℕ} (w : Fin m -> Q19) : ∃ Q : ℕ, 0 < Q ∧ ∀ h : Z19, ∃ n : ℕ, (Q : ℚ) ^ 2 * nsQ (pQ w (zQ h)) = (n : ℚ) := by
 classical
 let M : F19 -> Q19 := fun k i => pQ w (Pi.single k (1 : ℚ)) i; obtain ⟨Q, hQpos, hQpair⟩ := exCDf (fun p : F19 × F19 => M p.1 p.2); have hQM : ∀ k i : F19, ∃ z : ℤ, (Q : ℚ) * M k i = (z : ℚ) := fun k i => hQpair (k, i); choose zM hzM using hQM
 refine ⟨Q, hQpos, fun h => ?_⟩
 have hdecomp : zQ h = ∑ k : F19, (h k : ℚ) • Pi.single k (1 : ℚ) := by
   ext j; simp only [zQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [sum_eq_single j]
   · simp
   · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
   · intro hj; exact (hj (mem_univ j)).elim
 have hproj_lin : pQ w (zQ h) = ∑ k : F19, (h k : ℚ) • pQ w (Pi.single k (1 : ℚ)) := by
   rw [hdecomp]
   have hsum : ∀ (s : Finset (F19)) (f : F19 -> Q19), pQ w (∑ k ∈ s, f k) = ∑ k ∈ s, pQ w (f k) := by
     intro s f
     induction s using Finset.induction with
     | empty => simp [pQ, dQ]
     | insert a s ha ih => rw [sum_insert ha, pQa, ih, sum_insert ha]
   rw [hsum]; exact sum_congr rfl fun k _ => pQsm w (h k : ℚ) _
 let z : Z19 := fun i => ∑ k : F19, h k * zM k i
 have hz : ∀ i : F19, (Q : ℚ) * pQ w (zQ h) i = (z i : ℚ) := by
   intro i; rw [hproj_lin]; simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, Int.cast_sum, Int.cast_mul]
   refine sum_congr rfl fun k _ => ?_
   have h1 : (Q : ℚ) * ((h k : ℚ) * M k i) = (h k : ℚ) * ((Q : ℚ) * M k i) := by ring
   change (Q : ℚ) * ((h k : ℚ) * M k i) = (h k : ℚ) * (zM k i : ℚ); rw [h1, hzM k i]
 refine ⟨∑ i : F19, (z i).natAbs ^ 2, ?_⟩
 simp only [nsQ, dQ, mul_sum]; push_cast
 refine sum_congr rfl fun i _ => ?_
 have h1 : (Q : ℚ) ^ 2 * (pQ w (zQ h) i * pQ w (zQ h) i) = ((Q : ℚ) * pQ w (zQ h) i) ^ 2 := by ring
 rw [h1, hz i]; have h2 : ((z i).natAbs : ℚ) ^ 2 = (z i : ℚ) ^ 2 := by simp
 rw [h2]
lemma exMinP {v : R19} {m : ℕ} (w : Fin m -> Q19)
   (hex : ∃ h : Z19, inL v h ∧ pQ w (zQ h) ≠ 0) : ∃ h₀ : Z19, inL v h₀ ∧ pQ w (zQ h₀) ≠ 0 ∧ ∀ g : Z19, inL v g -> pQ w (zQ g) ≠ 0 →
       nsQ (pQ w (zQ h₀)) <= nsQ (pQ w (zQ g)) := by
 classical
 obtain ⟨Q, hQpos, hQ⟩ := exCDp w; have hQ2pos : (0 : ℚ) < (Q : ℚ) ^ 2 := by positivity
 let P : ℕ -> Prop := fun n =>
   0 < n ∧ ∃ h : Z19, inL v h ∧ (Q : ℚ) ^ 2 * nsQ (pQ w (zQ h)) = (n : ℚ)
 have hPex : ∃ n, P n := by
   obtain ⟨h, hL, hne⟩ := hex; obtain ⟨n, hn⟩ := hQ h
   have hnpos : 0 < n := by
     by_contra h0
     have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0; rw [hn0, Nat.cast_zero] at hn; have hns0 : nsQ (pQ w (zQ h)) = 0 := (mul_eq_zero.mp hn).resolve_left hQ2pos.ne'; exact hne ((nsQ0 _).mp hns0)
   exact ⟨n, hnpos, h, hL, hn⟩
 let n₀ := Nat.find hPex; have hn₀ : P n₀ := Nat.find_spec hPex; obtain ⟨hn₀pos, h₀, h₀L, h₀eq⟩ := hn₀
 have h₀ne : pQ w (zQ h₀) ≠ 0 := by
   intro h0; rw [h0, (nsQ0 0).mpr rfl, mul_zero] at h₀eq; have : n₀ = 0 := by exact_mod_cast h₀eq.symm
   omega
 refine ⟨h₀, h₀L, h₀ne, fun g hgL hgne => ?_⟩
 obtain ⟨ng, hng⟩ := hQ g
 have hngpos : 0 < ng := by
   by_contra h0
   have hng0 : ng = 0 := Nat.eq_zero_of_not_pos h0; rw [hng0, Nat.cast_zero] at hng; have hns0 : nsQ (pQ w (zQ g)) = 0 := (mul_eq_zero.mp hng).resolve_left hQ2pos.ne'; exact hgne ((nsQ0 _).mp hns0)
 have hle : n₀ <= ng := Nat.find_min' hPex ⟨hngpos, g, hgL, hng⟩; have hleQ : (Q : ℚ) ^ 2 * nsQ (pQ w (zQ h₀)) <= (Q : ℚ) ^ 2 * nsQ (pQ w (zQ g)) := by rw [h₀eq, hng]; exact_mod_cast hle
 exact le_of_mul_le_mul_left hleQ hQ2pos
structure Flg (v : R19) (m : ℕ) where
 h : Fin m -> Z19
 w : Fin m -> Q19
 hL : ∀ j, inL v (h j)
 wne : ∀ j, w j ≠ 0
 worth : ∀ j k, j ≠ k -> dQ (w j) (w k) = 0
 hexpand : ∀ j : Fin m, zQ (h j) = w j + ∑ l : Fin m with l < j, (dQ (zQ (h j)) (w l) / nsQ (w l)) • w l
 hred : ∀ j l : Fin m, l < j →
   |dQ (zQ (h j)) (w l) / nsQ (w l)| <= 1 / 2
 hmin : ∀ (k : Fin m) (g : Z19), inL v g →
   pQ (fun l : Fin k.val => w ⟨l.val, lt_trans l.isLt k.isLt⟩) (zQ g) ≠ 0 →
   nsQ (w k) <= nsQ (pQ (fun l : Fin k.val => w ⟨l.val, lt_trans l.isLt k.isLt⟩) (zQ g))
lemma Flg.dQhwlt {v : R19} {m : ℕ} (F : Flg v m)
   {j k : Fin m} (hjk : j < k) : dQ (zQ (F.h j)) (F.w k) = 0 := by
 rw [F.hexpand j, dQal, F.worth j k (ne_of_lt hjk), zero_add, dQsuml]
 refine sum_eq_zero fun l hl => ?_
 rw [mem_filter] at hl; rw [dQsml, F.worth l k (ne_of_lt (lt_trans hl.2 hjk)), mul_zero]
lemma Flg.dQhws {v : R19} {m : ℕ} (F : Flg v m)
   (j : Fin m) : dQ (zQ (F.h j)) (F.w j) = nsQ (F.w j) := by
 rw [F.hexpand j, dQal, dQsuml]
 have hsum : ∑ l ∈ univ.filter (fun l : Fin m => l < j), dQ ((dQ (zQ (F.h j)) (F.w l) / nsQ (F.w l)) • F.w l) (F.w j) = 0 := by
   refine sum_eq_zero fun l hl => ?_
   rw [mem_filter] at hl; rw [dQsml, F.worth l j (ne_of_lt hl.2), mul_zero]
 rw [hsum, add_zero]; rfl
lemma Flg.pQh0 {v : R19} {m : ℕ} (F : Flg v m)
   (j : Fin m) : pQ F.w (zQ (F.h j)) = 0 := by
 rw [F.hexpand j, pQa, pQ0s F.wne F.worth j, zero_add]
 have hsum : ∀ (s : Finset (Fin m)) (f : Fin m -> Q19), pQ F.w (∑ l ∈ s, f l) = ∑ l ∈ s, pQ F.w (f l) := by
   intro s f
   induction s using Finset.induction with
   | empty => simp [pQ, dQ]
   | insert a s ha ih => rw [sum_insert ha, pQa, ih, sum_insert ha]
 rw [hsum]
 refine sum_eq_zero fun l _ => ?_
 rw [pQsm, pQ0s F.wne F.worth l, smul_zero]
lemma Flg.dRwv {v : R19} {m : ℕ} (F : Flg v m) : ∀ j : Fin m, dR (qR (F.w j)) v = 0 := by
 intro j
 induction hval : j.val using Nat.strong_induction_on generalizing j with
 | ind n ih =>
   have hexp := congrArg qR (F.hexpand j)
   have hq_add : ∀ x y : Q19, qR (x + y) = qR x + qR y := fun x y => by
     ext i; simp [qR]
   have hq_smul : ∀ (c : ℚ) (x : Q19), qR (c • x) = (c : ℝ) • qR x := fun c x => by
     ext i; simp [qR]
   have hq_sum : ∀ (s : Finset (Fin m)) (f : Fin m -> Q19), qR (∑ l ∈ s, f l) = ∑ l ∈ s, qR (f l) := by intro s f; ext i; simp [qR]
   rw [qRzQ, hq_add, hq_sum] at hexp; have hdot := congrArg (fun x => dR x v) hexp; rw [F.hL j, dRal, dRsuml] at hdot
   have hsum0 : ∑ l ∈ univ.filter (fun l : Fin m => l < j), dR (qR ((dQ (zQ (F.h j)) (F.w l) / nsQ (F.w l)) • F.w l)) v = 0 := by
     refine sum_eq_zero fun l hl => ?_
     rw [mem_filter] at hl; rw [hq_smul, dRsml, ih l.val (hval ▸ hl.2) l rfl, mul_zero]
   rw [hsum0, add_zero] at hdot; exact hdot.symm
lemma Flg.sRed {v : R19} {m : ℕ} (F : Flg v m)
   (h₀ : Z19) (h₀L : inL v h₀) : ∃ h' : Z19, inL v h' ∧ pQ F.w (zQ h') = pQ F.w (zQ h₀) ∧ ∀ l : Fin m, |dQ (zQ h') (F.w l) / nsQ (F.w l)| <= 1 / 2 := by
 suffices ∀ t : ℕ, t <= m →
     ∃ h' : Z19, inL v h' ∧ pQ F.w (zQ h') = pQ F.w (zQ h₀) ∧ ∀ l : Fin m, t <= l.val -> |dQ (zQ h') (F.w l) / nsQ (F.w l)| <= 1 / 2 by
   obtain ⟨h', h'L, h'proj, h'red⟩ := this 0 (Nat.zero_le m); exact ⟨h', h'L, h'proj, fun l => h'red l (Nat.zero_le _)⟩
 intro t ht
 induction hd : m - t generalizing t with
 | zero =>
   refine ⟨h₀, h₀L, rfl, fun l hl => ?_⟩
   have : l.val < m := l.isLt; omega
 | succ d ih =>
   have ht1 : t + 1 <= m := by omega
   obtain ⟨h', h'L, h'proj, h'red⟩ := ih (t + 1) ht1 (by omega)
   let lt_idx : Fin m := ⟨t, by omega⟩
   let α : ℚ := dQ (zQ h') (F.w lt_idx) / nsQ (F.w lt_idx); let c : ℤ := round α; let h'' : Z19 := h' - c • F.h lt_idx; have hz'' : zQ h'' = zQ h' - (c : ℚ) • zQ (F.h lt_idx) := by ext i; simp [h'', zQ]
   refine ⟨h'', inL_sub h'L (inL_zsmul c (F.hL lt_idx)), ?_, ?_⟩
   · rw [hz'', pQs, pQsm, F.pQh0 lt_idx, smul_zero, sub_zero, h'proj]
   · intro l hl
     rcases eq_or_lt_of_le hl with hlt | hlt
     · have hl_eq : l = lt_idx := Fin.ext hlt.symm
       subst hl_eq; rw [hz'', dQsl, dQsml, F.dQhws lt_idx]; have hns : nsQ (F.w lt_idx) ≠ 0 := ((nsQp _).mpr (F.wne lt_idx)).ne'
       have hcalc : (dQ (zQ h') (F.w lt_idx) - (c : ℚ) * nsQ (F.w lt_idx)) / nsQ (F.w lt_idx) = α - c := by
         dsimp only [α]
         field_simp [hns]
       rw [hcalc]; exact abs_sub_round α
     · have hlt_fin : lt_idx < l := hlt
       rw [hz'', dQsl, dQsml, F.dQhwlt hlt_fin, mul_zero, sub_zero]; exact h'red l hlt
lemma Flg.extend {v : R19} {m : ℕ} (F : Flg v m)
   (hex : ∃ g : Z19, inL v g ∧ pQ F.w (zQ g) ≠ 0) : Nonempty (Flg v (m + 1)) := by
 obtain ⟨h₀, h₀L, h₀ne, h₀min⟩ := exMinP F.w hex; obtain ⟨h', h'L, h'proj, h'red⟩ := F.sRed h₀ h₀L; let w_new : Q19 := pQ F.w (zQ h'); have hw_new_ne : w_new ≠ 0 := by dsimp only [w_new]; rw [h'proj]; exact h₀ne
 let h1 : Fin (m + 1) -> Z19 := Fin.snoc F.h h'; let w1 : Fin (m + 1) -> Q19 := Fin.snoc F.w w_new
 have hw1_ne : ∀ j : Fin (m + 1), w1 j ≠ 0 := by
   intro j
   refine Fin.lastCases ?_ (fun j' => ?_) j
   · simpa [w1] using hw_new_ne
   · simpa [w1] using F.wne j'
 have hw1_orth : ∀ j k : Fin (m + 1), j ≠ k -> dQ (w1 j) (w1 k) = 0 := by
   intro j
   refine Fin.lastCases ?_ (fun j' => ?_) j
   · intro k
     refine Fin.lastCases (fun h => (h rfl).elim) (fun k' _ => ?_) k
     simpa [w1, w_new] using dQpQ F.wne F.worth (zQ h') k'
   · intro k
     refine Fin.lastCases (fun _ => ?_) (fun k' hjk' => ?_) k
     · rw [dQc]
       simpa [w1, w_new] using dQpQ F.wne F.worth (zQ h') j'
     · have hne' : j' ≠ k' := fun h => hjk' (congrArg Fin.castSucc h)
       simpa [w1] using F.worth j' k' hne'
 refine ⟨{
   h := h1
   w := w1
   hL := fun j => Fin.lastCases (by simpa [h1] using h'L) (fun j' => by simpa [h1] using F.hL j') j
   wne := hw1_ne
   worth := hw1_orth
   hexpand := fun j => by
     refine Fin.lastCases ?_ (fun j' => ?_) j
     · simp only [h1, w1, Fin.snoc_last]
       have hflt : univ.filter (fun l : Fin (m + 1) => l < Fin.last m) = univ.map Fin.castSuccEmb := by
         ext l; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]; constructor
         · intro hl; exact ⟨⟨l.val, hl⟩, rfl⟩
         · rintro ⟨l', rfl⟩; exact l'.isLt
       rw [hflt, sum_map]; simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]; dsimp only [w_new, pQ]; abel
     · simp only [h1, w1, Fin.snoc_castSucc]
       have hflt : univ.filter (fun l : Fin (m + 1) => l < j'.castSucc) = (univ.filter (fun l : Fin m => l < j')).map Fin.castSuccEmb := by
         ext l; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]; constructor
         · intro hl
           have hlm : l.val < m := lt_trans hl j'.isLt; exact ⟨⟨l.val, hlm⟩, hl, rfl⟩
         · rintro ⟨l', hl', rfl⟩; exact hl'
       rw [hflt, sum_map]; simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]; exact F.hexpand j'
   hred := fun j => by
     refine Fin.lastCases ?_ (fun j' => ?_) j
     · intro l hlj
       have hlm : l.val < m := hlj; let l' : Fin m := ⟨l.val, hlm⟩; have hl_eq : l = l'.castSucc := Fin.ext rfl; rw [hl_eq]; simpa [h1, w1] using h'red l'
     · intro l hlj
       have hlm : l.val < m := lt_trans hlj j'.isLt; let l' : Fin m := ⟨l.val, hlm⟩; have hl_eq : l = l'.castSucc := Fin.ext rfl; rw [hl_eq]; simpa [h1, w1] using F.hred j' l' hlj
   hmin := fun k => by
     refine Fin.lastCases ?_ (fun k' => ?_) k
     · intro g hgL hgne
       have hfn : (fun l : Fin m => w1 ⟨l.val, lt_trans l.isLt (Fin.last m).isLt⟩) = F.w := by ext l i; change w1 l.castSucc i = F.w l i; dsimp only [w1]; rw [Fin.snoc_castSucc]
       have hlast : w1 (Fin.last m) = w_new := by dsimp only [w1]; rw [Fin.snoc_last]
       change nsQ (w1 (Fin.last m)) <= nsQ (pQ (fun l : Fin m => w1 ⟨l.val, lt_trans l.isLt (Fin.last m).isLt⟩) (zQ g)); change pQ (fun l : Fin m => w1 ⟨l.val, lt_trans l.isLt (Fin.last m).isLt⟩) (zQ g) ≠ 0 at hgne; rw [hfn] at hgne ⊢; rw [hlast]; dsimp only [w_new]; rw [h'proj]; exact h₀min g hgL hgne
     · intro g hgL hgne
       have hfn : (fun l : Fin k'.val => w1 ⟨l.val, lt_trans l.isLt k'.castSucc.isLt⟩) = (fun l : Fin k'.val => F.w ⟨l.val, lt_trans l.isLt k'.isLt⟩) := by
         ext l i; have hlt : l.val < m := lt_trans l.isLt k'.isLt; change w1 (Fin.castSucc ⟨l.val, hlt⟩) i = F.w ⟨l.val, hlt⟩ i; dsimp only [w1]; rw [Fin.snoc_castSucc]
       have hcs : w1 k'.castSucc = F.w k' := by dsimp only [w1]; rw [Fin.snoc_castSucc]
       change nsQ (w1 k'.castSucc) <= nsQ (pQ (fun l : Fin k'.val => w1 ⟨l.val, lt_trans l.isLt k'.castSucc.isLt⟩) (zQ g)); change pQ (fun l : Fin k'.val => w1 ⟨l.val, lt_trans l.isLt k'.castSucc.isLt⟩) (zQ g) ≠ 0 at hgne; rw [hfn] at hgne ⊢; rw [hcs]; exact F.hmin k' g hgL hgne
 }⟩
lemma Flg.le_18 {v : R19} (hv : v ≠ 0) {m : ℕ} (F : Flg v m) : m <= 18 := by
 let u : Fin (m + 1) -> R19 := Fin.snoc (fun j => qR (F.w j)) v
 have hune : ∀ j, u j ≠ 0 := fun j => Fin.lastCases (by simpa [u] using hv)
   (fun j' => by
     simp only [u, Fin.snoc_castSucc]; intro h0; apply F.wne j'; ext i; have hi := congrFun h0 i; simpa [qR] using hi) j
 have huorth : ∀ j k, j ≠ k -> dR (u j) (u k) = 0 := by
   intro j
   refine Fin.lastCases ?_ (fun j' => ?_) j
   · intro k
     refine Fin.lastCases (fun h => (h rfl).elim) (fun k' _ => ?_) k
     simp only [u, Fin.snoc_last, Fin.snoc_castSucc]; rw [dRc]; exact F.dRwv k'
   · intro k
     refine Fin.lastCases (fun _ => ?_) (fun k' hjk' => ?_) k
     · simp only [u, Fin.snoc_last, Fin.snoc_castSucc]
       exact F.dRwv j'
     · simp only [u, Fin.snoc_castSucc, dRq]
       have hne' : j' ≠ k' := fun h => hjk' (congrArg Fin.castSucc h); rw [F.worth j' k' hne', Rat.cast_zero]
 have hli : LinearIndependent ℝ u := by
   rw [Fintype.linearIndependent_iff]; intro c hc k; have hdot := congrArg (fun x => dR x (u k)) hc; simp only [dRsuml, dRsml] at hdot; have h0 : dR 0 (u k) = 0 := by simp [dR]
   rw [h0, sum_eq_single k] at hdot
   · have hpos : dR (u k) (u k) ≠ 0 := by
       intro hkk; apply hune k; ext i; have hle := sqnsR (u k) i; have : (u k i) ^ 2 = 0 := le_antisymm (hle.trans hkk.le) (sq_nonneg _); exact sq_eq_zero_iff.mp this
     exact (mul_eq_zero.mp hdot).resolve_right hpos
   · intro j _ hjk; rw [huorth j k hjk, mul_zero]
   · intro hk; exact (hk (mem_univ k)).elim
 have hcard := hli.fintype_card_le_finrank; simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard; omega
lemma exCFlg {v : R19} (hv : v ≠ 0) : ∃ (r : ℕ) (F : Flg v r), r <= 18 ∧ ∀ g : Z19, inL v g -> pQ F.w (zQ g) = 0 := by
 suffices ∀ (d m : ℕ) (F : Flg v m), 18 - m = d →
     ∃ (r : ℕ) (F' : Flg v r), r <= 18 ∧ ∀ g : Z19, inL v g -> pQ F'.w (zQ g) = 0 by
   let F0 : Flg v 0 := {
     h := Fin.elim0
     w := Fin.elim0
     hL := fun j => j.elim0
     wne := fun j => j.elim0
     worth := fun j => j.elim0
     hexpand := fun j => j.elim0
     hred := fun j => j.elim0
     hmin := fun j => j.elim0
   }
   exact this 18 0 F0 rfl
 intro d
 induction d with
 | zero =>
   intro m F hm; have hm18 : m <= 18 := F.le_18 hv
   refine ⟨m, F, hm18, fun g hgL => ?_⟩
   by_contra hgne
   obtain ⟨F'⟩ := F.extend ⟨g, hgL, hgne⟩; have := F'.le_18 hv; omega
 | succ d ih =>
   intro m F hm
   by_cases hex : ∃ g : Z19, inL v g ∧ pQ F.w (zQ g) ≠ 0
   · obtain ⟨F'⟩ := F.extend hex
     exact ih (m + 1) F' (by omega)
   · push Not at hex
     exact ⟨m, F, F.le_18 hv, hex⟩
lemma Flg.intSp {v : R19} {r : ℕ} (F : Flg v r)
   (hcomp : ∀ g : Z19, inL v g -> pQ F.w (zQ g) = 0)
   (g : Z19) (hgL : inL v g) : ∃ c : Fin r -> ℤ, g = ∑ j : Fin r, c j • F.h j := by
 suffices ∀ (k : ℕ) (hk : k <= r) (g : Z19), inL v g →
     pQ (fun l : Fin k => F.w ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) (zQ g) = 0 →
     ∃ c : Fin k -> ℤ, g = ∑ l : Fin k, c l • F.h ⟨l.val, lt_of_lt_of_le l.isLt hk⟩ by
   have h0 : pQ (fun l : Fin r => F.w ⟨l.val, l.isLt⟩) (zQ g) = 0 := hcomp g hgL; obtain ⟨c, hc⟩ := this r le_rfl g hgL h0; exact ⟨c, hc⟩
 intro k
 induction k with
 | zero =>
   intro hk g _ hg0; rw [pQ0d] at hg0
   refine ⟨Fin.elim0, ?_⟩
   simp only [univ_eq_empty, sum_empty]; ext i; have hi := congrFun hg0 i; simpa [zQ] using hi
 | succ k ih =>
   intro hk g hgL hg0; let fk : Fin r := ⟨k, hk⟩; let wk : Fin k -> Q19 := fun l => F.w ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_succ_le hk)⟩; let wk1 : Fin (k + 1) -> Q19 := fun l => F.w ⟨l.val, lt_of_lt_of_le l.isLt hk⟩; have hsnoc : pQ wk1 (zQ g) = pQ wk (zQ g) - (dQ (zQ g) (F.w fk) / nsQ (F.w fk)) • F.w fk := by simpa [wk, wk1, fk] using pQsn wk1 (zQ g)
   have hproj_g : pQ wk (zQ g) = (dQ (zQ g) (F.w fk) / nsQ (F.w fk)) • F.w fk := by rw [hg0] at hsnoc; exact (sub_eq_zero.mp hsnoc.symm)
   have hproj_hk : pQ wk (zQ (F.h fk)) = F.w fk := by
     have hexp := F.hexpand fk; let emb : Fin k ↪ Fin r := ⟨fun l : Fin k => ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_succ_le hk)⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
     have hflt : univ.filter (fun l : Fin r => l < fk) = univ.map emb := by
       ext l; simp only [mem_filter, mem_univ, true_and, mem_map, emb]; constructor
       · intro hl; exact ⟨⟨l.val, hl⟩, Fin.ext rfl⟩
       · rintro ⟨l', rfl⟩; exact l'.isLt
     rw [hflt, sum_map] at hexp; rw [hexp, pQa]
     have hw_proj : pQ wk (F.w fk) = F.w fk := by
       unfold pQ
       have hsum0 : ∑ j : Fin k, (dQ (F.w fk) (wk j) / nsQ (wk j)) • wk j = 0 := by
         refine sum_eq_zero fun j _ => ?_
         have hne : fk ≠ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩ := fun h => Nat.ne_of_gt j.isLt (congrArg Fin.val h); rw [F.worth fk _ hne, zero_div, zero_smul]
       rw [hsum0, sub_zero]
     have hwk_ne : ∀ j : Fin k, wk j ≠ 0 := fun j => F.wne _
     have hwk_orth : ∀ a b : Fin k, a ≠ b -> dQ (wk a) (wk b) = 0 := fun a b hab =>
       F.worth _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
     have hSpr : pQ wk (∑ x : Fin k, (dQ (zQ (F.h fk)) (wk x) / nsQ (wk x)) • wk x) = 0 := by
       have hlin : ∀ (s : Finset (Fin k)) (f : Fin k -> Q19), pQ wk (∑ l ∈ s, f l) = ∑ l ∈ s, pQ wk (f l) := by
         intro s f
         induction s using Finset.induction with
         | empty => simp [pQ, dQ]
         | insert a s ha ihs => rw [sum_insert ha, pQa, ihs, sum_insert ha]
       rw [hlin]
       refine sum_eq_zero fun x _ => ?_
       rw [pQsm, pQ0s hwk_ne hwk_orth x, smul_zero]
     have hSeq : (∑ x : Fin k, (dQ (zQ (F.h fk)) (F.w (emb x)) / nsQ (F.w (emb x))) • F.w (emb x)) = ∑ x : Fin k, (dQ (zQ (F.h fk)) (wk x) / nsQ (wk x)) • wk x := rfl; rw [hw_proj, hSeq, hSpr, add_zero]
   let α : ℚ := dQ (zQ g) (F.w fk) / nsQ (F.w fk); let c0 : ℤ := round α; let g' : Z19 := g - c0 • F.h fk; have hg'L : inL v g' := inL_sub hgL (inL_zsmul c0 (F.hL fk)); have hzg' : zQ g' = zQ g - (c0 : ℚ) • zQ (F.h fk) := by ext i; simp [g', zQ]
   have hproj_g' : pQ wk (zQ g') = (α - c0) • F.w fk := by rw [hzg', pQs, pQsm, hproj_g, hproj_hk, sub_smul]
   have hg'0 : pQ wk (zQ g') = 0 := by
     by_contra hne
     have hmin := F.hmin fk g' hg'L hne; rw [hproj_g', nsQsm] at hmin; have hpos : 0 < nsQ (F.w fk) := (nsQp _).mpr (F.wne fk); have habs : |α - c0| <= 1 / 2 := abs_sub_round α
     have hsq : (α - c0) ^ 2 <= 1 / 4 := by
       have h1 : |α - c0| ^ 2 <= (1 / 2 : ℚ) ^ 2 := by nlinarith [abs_nonneg (α - c0)]
       rw [sq_abs] at h1; linarith
     nlinarith
   obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hk) g' hg'L hg'0
   refine ⟨Fin.snoc c c0, ?_⟩
   rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]; have hSeq : ∑ i : Fin k, c i • F.h ⟨i.val, lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) hk⟩ = g' := hc.symm; rw [hSeq]; dsimp only [g', fk]; abel
lemma Flg.lvS {v : R19} {r : ℕ} (F : Flg v r)
   (t : ℕ) (ht : t + 1 < r) : (3 / 4 : ℚ) * nsQ (F.w ⟨t, Nat.lt_of_succ_lt ht⟩) <= nsQ (F.w ⟨t + 1, ht⟩) := by
 let ft : Fin r := ⟨t, Nat.lt_of_succ_lt ht⟩; let ft1 : Fin r := ⟨t + 1, ht⟩; let wt : Fin t -> Q19 := fun l => F.w ⟨l.val, lt_trans l.isLt ft.isLt⟩; let α : ℚ := dQ (zQ (F.h ft1)) (F.w ft) / nsQ (F.w ft)
 have hproj : pQ wt (zQ (F.h ft1)) = F.w ft1 + α • F.w ft := by
   have hexp := F.hexpand ft1
   have hflt : univ.filter (fun l : Fin r => l < ft1) = insert ft (univ.filter (fun l : Fin r => l < ft)) := by
     ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, ft, ft1]; omega
   have hnotmem : ft ∉ univ.filter (fun l : Fin r => l < ft) := by simp
   rw [hflt, sum_insert hnotmem] at hexp; let emb : Fin t ↪ Fin r := ⟨fun l : Fin t => ⟨l.val, lt_trans l.isLt ft.isLt⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
   have hflt2 : univ.filter (fun l : Fin r => l < ft) = univ.map emb := by
     ext l; simp only [mem_filter, mem_univ, true_and, mem_map, emb]; constructor
     · intro hl; exact ⟨⟨l.val, hl⟩, Fin.ext rfl⟩
     · rintro ⟨l', rfl⟩; exact l'.isLt
   rw [hflt2, sum_map] at hexp; rw [hexp, pQa, pQa]
   have hproj_w : ∀ k : Fin r, t <= k.val -> pQ wt (F.w k) = F.w k := by
     intro k hk; unfold pQ
     have h0 : ∑ j : Fin t, (dQ (F.w k) (wt j) / nsQ (wt j)) • wt j = 0 := by
       refine sum_eq_zero fun j _ => ?_
       have hne : k ≠ ⟨j.val, lt_trans j.isLt ft.isLt⟩ := fun h => by
         have := congrArg Fin.val h; dsimp at this; omega
       rw [F.worth k _ hne, zero_div, zero_smul]
     rw [h0, sub_zero]
   have hwt_ne : ∀ j : Fin t, wt j ≠ 0 := fun j => F.wne _
   have hwt_orth : ∀ a b : Fin t, a ≠ b -> dQ (wt a) (wt b) = 0 := fun a b hab =>
     F.worth _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
   have hsum0 : pQ wt (∑ x : Fin t, (dQ (zQ (F.h ft1)) (wt x) / nsQ (wt x)) • wt x) = 0 := by
     have hlin : ∀ (s : Finset (Fin t)) (f : Fin t -> Q19), pQ wt (∑ l ∈ s, f l) = ∑ l ∈ s, pQ wt (f l) := by
       intro s f
       induction s using Finset.induction with
       | empty => simp [pQ, dQ]
       | insert a s ha ihs => rw [sum_insert ha, pQa, ihs, sum_insert ha]
     rw [hlin]
     refine sum_eq_zero fun x _ => ?_
     rw [pQsm, pQ0s hwt_ne hwt_orth x, smul_zero]
   have hSeq : (∑ x : Fin t, (dQ (zQ (F.h ft1)) (F.w (emb x)) / nsQ (F.w (emb x))) • F.w (emb x)) = ∑ x : Fin t, (dQ (zQ (F.h ft1)) (wt x) / nsQ (wt x)) • wt x := rfl; rw [hproj_w ft1 (Nat.le_succ t), pQsm, hproj_w ft le_rfl, hSeq, hsum0, add_zero]
 have horth_step : dQ (F.w ft1) (α • F.w ft) = 0 := by rw [dQc, dQsml, F.worth ft ft1 (by intro h; have := congrArg Fin.val h; dsimp [ft, ft1] at this; omega), mul_zero]
 have hns_proj : nsQ (pQ wt (zQ (F.h ft1))) = nsQ (F.w ft1) + α ^ 2 * nsQ (F.w ft) := by rw [hproj, nsQao horth_step, nsQsm]
 have hne_proj : pQ wt (zQ (F.h ft1)) ≠ 0 := by
   intro h0; rw [h0, (nsQ0 0).mpr rfl] at hns_proj; have h1 : 0 < nsQ (F.w ft1) := (nsQp _).mpr (F.wne ft1); have h2 : 0 <= α ^ 2 * nsQ (F.w ft) := mul_nonneg (sq_nonneg _) (nsQnn _); linarith
 have hmin := F.hmin ft (F.h ft1) (F.hL ft1) hne_proj; rw [hns_proj] at hmin; have hred : |α| <= 1 / 2 := F.hred ft1 ft (Nat.lt_succ_self t)
 have hsq : α ^ 2 <= 1 / 4 := by
   have h1 : |α| ^ 2 <= (1 / 2 : ℚ) ^ 2 := by nlinarith [abs_nonneg α]
   rw [sq_abs] at h1; linarith
 have hpos_ft : 0 <= nsQ (F.w ft) := nsQnn _; nlinarith
lemma Flg.lvL {v : R19} {r : ℕ} (F : Flg v r)
   {k j : Fin r} (hkj : k <= j) : (3 / 4 : ℚ) ^ (j.val - k.val) * nsQ (F.w k) <= nsQ (F.w j) := by
 induction hd : j.val - k.val generalizing j with
 | zero =>
   have hjk : j = k := Fin.ext (by omega)
   subst hjk; simp
 | succ d ih =>
   have hjlt : j.val < r := j.isLt; have hjpos : 0 < j.val := by omega
   let j' : Fin r := ⟨j.val - 1, by omega⟩
   have hkj' : k <= j' := by show k.val <= j.val - 1; omega
   have hih := ih hkj' (by show (j.val - 1) - k.val = d; omega)
   have hstep := F.lvS (j.val - 1) (by omega)
   have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
   rw [hj_eq] at hstep
   calc (3 / 4 : ℚ) ^ (d + 1) * nsQ (F.w k)
       = (3 / 4 : ℚ) * ((3 / 4 : ℚ) ^ d * nsQ (F.w k)) := by rw [pow_succ']; ring
     _ <= (3 / 4 : ℚ) * nsQ (F.w j') := by linarith
     _ <= nsQ (F.w j) := hstep
lemma Flg.nsQh {v : R19} {r : ℕ} (F : Flg v r) (k : Fin r) : nsQ (zQ (F.h k)) ≤
     nsQ (F.w k) + (1 / 4 : ℚ) * ∑ l : Fin r with l < k, nsQ (F.w l) := by
 rw [F.hexpand k]
 have h0 : dQ (F.w k) (∑ l ∈ univ.filter (fun l : Fin r => l < k), (dQ (zQ (F.h k)) (F.w l) / nsQ (F.w l)) • F.w l) = 0 := by
   rw [dQc, dQsuml]
   refine sum_eq_zero fun l hl => ?_
   rw [mem_filter] at hl; rw [dQsml, F.worth l k (ne_of_lt hl.2), mul_zero]
 rw [nsQao h0]
 rw [nsQso _ _ (fun a _ b _ hab => by
   rw [dQsml, dQsmr, F.worth a b hab, mul_zero, mul_zero])]
 rw [mul_sum]
 gcongr with l hl
 rw [mem_filter] at hl; rw [nsQsm]; have hred := F.hred k l hl.2
 have hsq : (dQ (zQ (F.h k)) (F.w l) / nsQ (F.w l)) ^ 2 <= 1 / 4 := by
   have h1 : |dQ (zQ (F.h k)) (F.w l) / nsQ (F.w l)| ^ 2 <= (1 / 2 : ℚ) ^ 2 := by nlinarith [abs_nonneg (dQ (zQ (F.h k)) (F.w l) / nsQ (F.w l))]
   rw [sq_abs] at h1; linarith
 exact mul_le_mul_of_nonneg_right hsq (nsQnn _)
lemma Flg.oRnd {v : R19} {r : ℕ} (F : Flg v r)
   (hcomp : ∀ g : Z19, inL v g -> pQ F.w (zQ g) = 0)
   (m : ℕ) (y : R19)
   (hy : ∀ j : Fin r, j.val < m -> dR (qR (F.w j)) y = 0) : ∃ z : R19, (∀ g : Z19, inL v g -> ∃ n : ℤ, dR (zR g) (y + z) = (n : ℝ)) ∧ nsR z <= (1 / 4 : ℝ) * ∑ j : Fin r with m <= j.val, 1 / (nsQ (F.w j) : ℝ) := by
 have hstep : ∀ (k : ℕ) (hk : k <= r), ∃ β : Fin k -> ℝ, (∀ j : Fin k, j.val < m -> β j = 0) ∧ (∀ j : Fin k, |β j| <= 1 / 2) ∧ (∀ j : Fin k, ∃ n : ℤ, dR (zR (F.h ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))
           (y + ∑ l : Fin k, (β l / (nsQ (F.w ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) : ℝ)) •
               qR (F.w ⟨l.val, lt_of_lt_of_le l.isLt hk⟩)) = (n : ℝ)) := by
   intro k
   induction k with
   | zero =>
     intro _; exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
   | succ k ih =>
     intro hk; have hk' : k <= r := Nat.le_of_succ_le hk; obtain ⟨β, hβ0, hβbd, hβint⟩ := ih hk'; let fk : Fin r := ⟨k, hk⟩
     let zk : R19 := ∑ l : Fin k, (β l / (nsQ (F.w ⟨l.val, lt_of_lt_of_le l.isLt hk'⟩) : ℝ)) •
         qR (F.w ⟨l.val, lt_of_lt_of_le l.isLt hk'⟩)
     let S : ℝ := dR (zR (F.h fk)) (y + zk); let βnew : ℝ := if k < m then 0 else (round S : ℝ) - S; have hβnew_zero : k < m -> βnew = 0 := fun hkm => by simp [βnew, hkm]
     have hβnew_bd : |βnew| <= 1 / 2 := by
       dsimp only [βnew]
       split_ifs
       · norm_num
       · rw [abs_sub_comm]; exact abs_sub_round S
     let β1 : Fin (k + 1) -> ℝ := Fin.snoc β βnew
     let zk1 : R19 := ∑ l : Fin (k + 1), (β1 l / (nsQ (F.w ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) : ℝ)) •
         qR (F.w ⟨l.val, lt_of_lt_of_le l.isLt hk⟩)
     have hzk1 : zk1 = zk + (βnew / (nsQ (F.w fk) : ℝ)) • qR (F.w fk) := by
       dsimp only [zk1]; rw [Fin.sum_univ_castSucc]; simp only [β1, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]; rfl
     refine ⟨β1, ?_, ?_, ?_⟩
     · intro j
       refine Fin.lastCases ?_ (fun j' => ?_) j
       · intro hj
         simp only [β1, Fin.snoc_last]; exact hβnew_zero (by simpa using hj)
       · intro hj
         simp only [β1, Fin.snoc_castSucc]; exact hβ0 j' (by simpa using hj)
     · intro j
       refine Fin.lastCases ?_ (fun j' => ?_) j
       · simp only [β1, Fin.snoc_last]; exact hβnew_bd
       · simp only [β1, Fin.snoc_castSucc]; exact hβbd j'
     · intro j; change ∃ n : ℤ, dR (zR (F.h ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) (y + zk1) = (n : ℝ); rw [hzk1, ← add_assoc, dRar, dRsmr]
       refine Fin.lastCases ?_ (fun j' => ?_) j
       · change ∃ n : ℤ, S + (βnew / (nsQ (F.w fk) : ℝ)) * dR (zR (F.h fk)) (qR (F.w fk)) = (n : ℝ)
         have hdot_self : dR (zR (F.h fk)) (qR (F.w fk)) = (nsQ (F.w fk) : ℝ) := by rw [← qRzQ, dRq, F.dQhws fk]
         have hns_ne : (nsQ (F.w fk) : ℝ) ≠ 0 := by
           have hpos : (0 : ℚ) < nsQ (F.w fk) := (nsQp _).mpr (F.wne fk); exact_mod_cast hpos.ne'
         rw [hdot_self, div_mul_cancel₀ _ hns_ne]
         by_cases hkm : k < m
         · rw [hβnew_zero hkm, add_zero]
           refine ⟨0, ?_⟩
           rw [Int.cast_zero]
           have hzk0 : zk = 0 := by
             dsimp only [zk]
             refine sum_eq_zero fun l _ => ?_
             rw [hβ0 l (lt_trans l.isLt hkm), zero_div, zero_smul]
           dsimp only [S]; rw [hzk0, add_zero]; have hexp := congrArg qR (F.hexpand fk); have hq_add : ∀ x₁ x₂ : Q19, qR (x₁ + x₂) = qR x₁ + qR x₂ := fun x₁ x₂ => by ext i; simp [qR]
           have hq_smul : ∀ (c : ℚ) (x₁ : Q19), qR (c • x₁) = (c : ℝ) • qR x₁ := fun c x₁ => by ext i; simp [qR]
           have hq_sum : ∀ (s : Finset (Fin r)) (f : Fin r -> Q19), qR (∑ l ∈ s, f l) = ∑ l ∈ s, qR (f l) := fun s f => by ext i; simp [qR]
           rw [qRzQ, hq_add, hq_sum] at hexp; rw [hexp, dRal, hy fk hkm, zero_add, dRsuml]
           refine sum_eq_zero fun l hl => ?_
           rw [mem_filter] at hl; rw [hq_smul, dRsml, hy l (lt_trans hl.2 hkm), mul_zero]
         · dsimp only [βnew]
           simp only [hkm, ↓reduceIte]; exact ⟨round S, by ring⟩
       · have hjlt : (⟨j'.val, lt_of_lt_of_le (Nat.lt_succ_of_lt j'.isLt) hk⟩ : Fin r) < fk := j'.isLt
         have hdot0 : dR (zR (F.h ⟨j'.castSucc.val, lt_of_lt_of_le j'.castSucc.isLt hk⟩))
             (qR (F.w fk)) = 0 := by
           rw [← qRzQ, dRq]; have : dQ (zQ (F.h ⟨j'.val, lt_of_lt_of_le (Nat.lt_succ_of_lt j'.isLt) hk⟩)) (F.w fk) = 0 := F.dQhwlt hjlt; simpa using congrArg (fun q : ℚ => (q : ℝ)) this
         rw [hdot0, mul_zero, add_zero]; exact hβint j'
 obtain ⟨β, hβ0, hβbd, hβint⟩ := hstep r le_rfl; let z : R19 := ∑ l : Fin r, (β l / (nsQ (F.w l) : ℝ)) • qR (F.w l)
 refine ⟨z, ?_, ?_⟩
 · intro g hgL
   obtain ⟨c, rfl⟩ := F.intSp hcomp g hgL; choose n hn using hβint
   refine ⟨∑ j : Fin r, c j * n j, ?_⟩
   have hzsum : zR (∑ j : Fin r, c j • F.h j) = ∑ j : Fin r, (c j : ℝ) • zR (F.h j) := by ext i; simp [zR]
   rw [hzsum, dRsuml, Int.cast_sum]
   refine sum_congr rfl fun j _ => ?_
   rw [dRsml, hn j, Int.cast_mul]
 · have horthR : ∀ a ∈ (univ : Finset (Fin r)), ∀ b ∈ (univ : Finset (Fin r)), a ≠ b →
       dR ((β a / (nsQ (F.w a) : ℝ)) • qR (F.w a))
         ((β b / (nsQ (F.w b) : ℝ)) • qR (F.w b)) = 0 := by
     intro a _ b _ hab; rw [dRsml, dRsmr, dRq, F.worth a b hab, Rat.cast_zero, mul_zero, mul_zero]
   rw [nsRso _ _ horthR]
   have hterm : ∀ l : Fin r, nsR ((β l / (nsQ (F.w l) : ℝ)) • qR (F.w l)) = (β l) ^ 2 / (nsQ (F.w l) : ℝ) := by
     intro l; rw [nsRsm, nsRq]; have hpos : (0 : ℝ) < (nsQ (F.w l) : ℝ) := by exact_mod_cast (nsQp _).mpr (F.wne l)
     field_simp [hpos.ne']
   simp_rw [hterm]; rw [← sum_filter_add_sum_filter_not univ (fun j : Fin r => m <= j.val)]
   have hlow0 : ∑ l ∈ univ.filter (fun j : Fin r => ¬ m <= j.val), (β l) ^ 2 / (nsQ (F.w l) : ℝ) = 0 := by
     refine sum_eq_zero fun l hl => ?_
     rw [mem_filter] at hl; rw [hβ0 l (Nat.lt_of_not_le hl.2)]; simp
   rw [hlow0, add_zero, mul_sum]
   refine sum_le_sum fun l _ => ?_
   have hpos : (0 : ℝ) < (nsQ (F.w l) : ℝ) := by exact_mod_cast (nsQp _).mpr (F.wne l)
   have hsq : (β l) ^ 2 <= 1 / 4 := by
     have h1 : |β l| ^ 2 <= (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (β l), hβbd l]
     rw [sq_abs] at h1; linarith
   have h1 : (β l) ^ 2 / (nsQ (F.w l) : ℝ) <= (1 / 4 : ℝ) / (nsQ (F.w l) : ℝ) := div_le_div_of_nonneg_right hsq hpos.le; linarith [show (1 / 4 : ℝ) * (1 / (nsQ (F.w l) : ℝ)) = (1 / 4 : ℝ) / (nsQ (F.w l) : ℝ) by ring]
lemma exFew {m : ℕ} (w : Fin m -> R19)
   (v : R19) (hv : ∀ i, v i ≠ 0) (horth : ∀ j : Fin m, dR (w j) v = 0) : ∃ (u : R19) (a : Fin (m + 1) -> ℝ), (∀ j : Fin m, dR (w j) u = 0) ∧ (∀ l : Fin (m + 1), 0 < a l) ∧ (∀ i : F19, ∃ l : Fin (m + 1), |u i| = a l) := by
 classical
 suffices ∀ (d : ℕ) (u : R19), (∀ i, u i ≠ 0) →
     (∀ j : Fin m, dR (w j) u = 0) →
     (univ.image (fun i : F19 => |u i|)).card = d →
     ∃ (u' : R19) (a : Fin (m + 1) -> ℝ), (∀ j : Fin m, dR (w j) u' = 0) ∧ (∀ l : Fin (m + 1), 0 < a l) ∧ (∀ i : F19, ∃ l : Fin (m + 1), |u' i| = a l) by
   exact this _ v hv horth rfl
 intro d
 induction d using Nat.strong_induction_on with
 | ind d ih =>
   intro u hu huorth hcard; let S : Finset ℝ := univ.image (fun i : F19 => |u i|); have hScard : S.card = d := hcard
   have hSpos : ∀ x ∈ S, 0 < x := by
     intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact abs_pos.mpr (hu i)
   have hSne : S.Nonempty := ⟨|u 0|, mem_image_of_mem _ (mem_univ 0)⟩
   by_cases hle : d <= m + 1
   · -- Enumerate S via Fin d and pad to Fin (m + 1) using `|u 0|`
     let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
     let a : Fin (m + 1) -> ℝ := fun l =>
       if hl : l.val < d then (e ⟨l.val, hl⟩ : ℝ) else |u 0|
     refine ⟨u, a, huorth, ?_, ?_⟩
     · intro l; dsimp only [a]
       split_ifs with hl
       · exact hSpos _ (e ⟨l.val, hl⟩).2
       · exact abs_pos.mpr (hu 0)
     · intro i
       have hmem : |u i| ∈ S := mem_image_of_mem _ (mem_univ i); let r : Fin d := e.symm ⟨|u i|, hmem⟩
       refine ⟨⟨r.val, lt_of_lt_of_le r.isLt hle⟩, ?_⟩
       dsimp only [a]; simp only [r.isLt, ↓reduceDIte]; have hr : e r = ⟨|u i|, hmem⟩ := e.apply_symm_apply _; exact (congrArg Subtype.val hr).symm
   · -- d >= m + 2: find a 2D subspace in ker T and merge two speeds while keeping all positive
     have hd_gt : m + 1 < d := Nat.lt_of_not_le hle; let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
     let aval : Fin d -> ℝ := fun r => (e r : ℝ); have haval_pos : ∀ r : Fin d, 0 < aval r := fun r => hSpos _ (e r).2
     have haval_inj : Function.Injective aval := fun r₁ r₂ h =>
       e.injective (Subtype.ext h)
     let c : F19 -> Fin d := fun i =>
       e.symm ⟨|u i|, mem_image_of_mem _ (mem_univ i)⟩
     have hc_eq : ∀ i : F19, aval (c i) = |u i| := fun i => by
       dsimp only [aval, c]; exact congrArg Subtype.val (e.apply_symm_apply _)
     let sgn : R19 := fun i => if 0 < u i then 1 else -1
     have hsgn_abs : ∀ i : F19, |sgn i| = 1 := fun i => by
       dsimp only [sgn]; split_ifs <;> norm_num
     have hsgn_mul : ∀ i : F19, sgn i * |u i| = u i := fun i => by
       dsimp only [sgn]
       split_ifs with h
       · rw [one_mul, abs_of_pos h]
       · have hlt : u i < 0 := lt_of_le_of_ne (not_lt.mp h) (hu i)
         rw [abs_of_neg hlt]; ring
     let T : (Fin d -> ℝ) →ₗ[ℝ] (Fin m -> ℝ) := {
       toFun := fun x j => ∑ i : F19, w j i * (sgn i * x (c i))
       map_add' := fun x y => by
         ext j; simp only [Pi.add_apply, mul_add, sum_add_distrib]
       map_smul' := fun r x => by
         ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
         refine sum_congr rfl fun i _ => by ring
     }
     have hT_aval : T aval = 0 := by ext j; change ∑ i : F19, w j i * (sgn i * aval (c i)) = 0; simp_rw [hc_eq, hsgn_mul]; exact huorth j
     have hker_ge : 2 <= Module.finrank ℝ (LinearMap.ker T) := by
       have h1 := LinearMap.finrank_range_add_finrank_ker T; have h2 : Module.finrank ℝ (LinearMap.range T) <= m := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range T)
       have h3 : Module.finrank ℝ (Fin d -> ℝ) = d := Module.finrank_fin_fun ℝ; omega
     have haval_ne : aval ≠ 0 := by
       intro h0; have hpos := haval_pos ⟨0, by omega⟩
       rw [h0] at hpos; exact lt_irrefl 0 hpos
     have hex_b : ∃ b : Fin d -> ℝ, b ∈ LinearMap.ker T ∧ b ∉ Submodule.span ℝ {aval} := by
       by_contra hno
       push Not at hno; have hle_span : LinearMap.ker T <= Submodule.span ℝ {aval} := fun b hb => hno b hb; have hle_fr : Module.finrank ℝ (LinearMap.ker T) <= Module.finrank ℝ (Submodule.span ℝ {aval}) := Submodule.finrank_mono hle_span; have h1 : Module.finrank ℝ (Submodule.span ℝ {aval}) = 1 := finrank_span_singleton haval_ne; omega
     obtain ⟨b, hb_ker, hb_not_span⟩ := hex_b; have hd_pos : 0 < d := by omega
     have huniv_ne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, mem_univ _⟩; obtain ⟨r₀, _, hr₀_min⟩ := exists_min_image univ aval huniv_ne; let b' : Fin d -> ℝ := b - (b r₀ / aval r₀) • aval; have hb'_ker : b' ∈ LinearMap.ker T := by change T b' = 0; rw [map_sub, map_smul, hb_ker, hT_aval, smul_zero, sub_zero]
     have hb'_r₀ : b' r₀ = 0 := by
       dsimp only [b']; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ (haval_pos r₀).ne', sub_self]
     have hb'_ne : b' ≠ 0 := by
       intro h0; apply hb_not_span; have hb_eq : b = (b r₀ / aval r₀) • aval := sub_eq_zero.mp h0; rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
     have hex_neg : ∃ b'' : Fin d -> ℝ, b'' ∈ LinearMap.ker T ∧ b'' r₀ = 0 ∧ ∃ s : Fin d, b'' s < 0 := by
       have ⟨s, hs⟩ : ∃ s : Fin d, b' s ≠ 0 := by
         by_contra hall
         push Not at hall; exact hb'_ne (funext hall)
       rcases lt_or_gt_of_ne hs with hlt | hgt
       · exact ⟨b', hb'_ker, hb'_r₀, s, hlt⟩
       · refine ⟨-b', ?_, ?_, s, neg_lt_zero.mpr hgt⟩
         · change T (-b') = 0; rw [map_neg, hb'_ker, neg_zero]
         · simp [hb'_r₀]
     obtain ⟨b'', hb''_ker, hb''_r₀, s₀, hs₀⟩ := hex_neg; let Neg : Finset (Fin d) := univ.filter (fun r : Fin d => b'' r < 0); have hNeg_ne : Neg.Nonempty := ⟨s₀, mem_filter.mpr ⟨mem_univ _, hs₀⟩⟩; obtain ⟨rstar, hrstar_mem, hrstar_min⟩ := exists_min_image Neg (fun r => aval r / (-b'' r)) hNeg_ne; have hrstar_neg : b'' rstar < 0 := (mem_filter.mp hrstar_mem).2; have hrstar_ne : rstar ≠ r₀ := fun h => by rw [h, hb''_r₀] at hrstar_neg; exact lt_irrefl 0 hrstar_neg
     have haval_lt : aval r₀ < aval rstar := lt_of_le_of_ne (hr₀_min rstar (mem_univ _)) (fun h => hrstar_ne (haval_inj h.symm)); let tstar : ℝ := (aval rstar - aval r₀) / (-b'' rstar); have htstar_pos : 0 < tstar := div_pos (sub_pos.mpr haval_lt) (neg_pos.mpr hrstar_neg)
     have htstar_lt : tstar < aval rstar / (-b'' rstar) := by
       apply div_lt_div_of_pos_right _ (neg_pos.mpr hrstar_neg); linarith [haval_pos r₀]
     let xnew : Fin d -> ℝ := fun r => aval r + tstar * b'' r
     have hxnew_pos : ∀ r : Fin d, 0 < xnew r := by
       intro r; dsimp only [xnew]
       by_cases hr : b'' r < 0
       · have hmem : r ∈ Neg := mem_filter.mpr ⟨mem_univ _, hr⟩
         have hle_t : aval rstar / (-b'' rstar) <= aval r / (-b'' r) := hrstar_min r hmem; have hlt_r : tstar < aval r / (-b'' r) := lt_of_lt_of_le htstar_lt hle_t; have hmul : tstar * (-b'' r) < aval r := (lt_div_iff₀ (neg_pos.mpr hr)).mp hlt_r; linarith
       · have hge : 0 <= b'' r := not_lt.mp hr
         linarith [haval_pos r, mul_nonneg htstar_pos.le hge]
     have hxnew_eq : xnew rstar = xnew r₀ := by
       dsimp only [xnew, tstar]; rw [hb''_r₀, mul_zero, add_zero]; have hne : b'' rstar ≠ 0 := hrstar_neg.ne; have hcalc : (aval rstar - aval r₀) / (-b'' rstar) * b'' rstar = -(aval rstar - aval r₀) := by field_simp [hne]
       linarith
     let u' : R19 := fun i => sgn i * xnew (c i)
     have hu'_ne : ∀ i : F19, u' i ≠ 0 := fun i =>
       mul_ne_zero (by intro h; have := hsgn_abs i; rw [h, abs_zero] at this; norm_num at this)
         (hxnew_pos (c i)).ne'
     have hu'_abs : ∀ i : F19, |u' i| = xnew (c i) := fun i => by
       dsimp only [u']; rw [abs_mul, hsgn_abs i, one_mul, abs_of_pos (hxnew_pos (c i))]
     have hu'_orth : ∀ j : Fin m, dR (w j) u' = 0 := by
       intro j; have hTx : T (aval + tstar • b'') = 0 := by rw [map_add, map_smul, hT_aval, hb''_ker, smul_zero, add_zero]
       have hTj := congrFun hTx j; simpa [T, dR, u', xnew, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hTj
     have hClt : (univ.image (fun i : F19 => |u' i|)).card < d := by
       have hsub : univ.image (fun i : F19 => |u' i|) ⊆ (univ.erase rstar).image xnew := by
         intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; rw [hu'_abs i]
         by_cases hci : c i = rstar
         · rw [hci, hxnew_eq]; exact mem_image_of_mem xnew (mem_erase.mpr ⟨hrstar_ne.symm, mem_univ _⟩)
         · exact mem_image_of_mem xnew (mem_erase.mpr ⟨hci, mem_univ _⟩)
       calc (univ.image (fun i : F19 => |u' i|)).card
           <= ((univ.erase rstar).image xnew).card := card_le_card hsub
         _ <= (univ.erase rstar).card := card_image_le
         _ = d - 1 := by simp [card_erase_of_mem (mem_univ rstar)]
         _ < d := by omega
     exact ih _ hClt u' hu'_ne hu'_orth rfl
lemma cIccL {a b : ℝ} (hab : a <= b) : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) <= b - a + 1 := by
 by_cases h : ⌈a⌉ <= ⌊b⌋
 · have hcard : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ((⌊b⌋ - ⌈a⌉ + 1 : ℤ) : ℝ) := by
     rw [Int.card_Icc]; have hnn : 0 <= ⌊b⌋ + 1 - ⌈a⌉ := by omega
     rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
   rw [hcard]; push_cast; linarith [Int.floor_le b, Int.le_ceil a]
 · have hempty : Icc ⌈a⌉ ⌊b⌋ = ∅ := Icc_eq_empty h
   rw [hempty, card_empty, Nat.cast_zero]; linarith
lemma cIccG {a b : ℝ} (hab : 1 <= b - a) : b - a - 1 <= ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) := by
 have h1 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b; have h2 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a; have hlt : (⌈a⌉ : ℝ) < (⌊b⌋ : ℝ) + 1 := by linarith
 have hle : ⌈a⌉ <= ⌊b⌋ := by
   have : ⌈a⌉ < ⌊b⌋ + 1 := by exact_mod_cast hlt
   omega
 have hcard : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ((⌊b⌋ - ⌈a⌉ + 1 : ℤ) : ℝ) := by
   rw [Int.card_Icc]; have hnn : 0 <= ⌊b⌋ + 1 - ⌈a⌉ := by omega
   rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
 rw [hcard]; push_cast; linarith
lemma cBadLe {θ δ : ℝ} (hθ : 0 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
   (q : ℤ) (M : ℕ) : (((range M).filter (fun p : ℕ => rho ((((p : ℤ) - q : ℤ) : ℝ) * θ) <= δ)).card : ℝ) ≤
     ((M : ℝ) * θ + 2) * (2 * δ / θ + 1) := by
 classical
 let A : ℝ := -(q : ℝ) * θ - δ; let B : ℝ := (M : ℝ) * θ - (q : ℝ) * θ + δ
 have hAB : A <= B := by
   dsimp only [A, B]; have hM : (0 : ℝ) <= (M : ℝ) * θ := mul_nonneg (Nat.cast_nonneg M) hθ.le; linarith
 let Ms : Finset ℤ := Icc ⌈A⌉ ⌊B⌋
 let Ps : ℤ -> Finset ℕ := fun m =>
   (range M).filter (fun p : ℕ => |(((p : ℤ) - q : ℤ) : ℝ) * θ - (m : ℝ)| <= δ)
 have hsub : (range M).filter (fun p : ℕ => rho ((((p : ℤ) - q : ℤ) : ℝ) * θ) <= δ) ⊆ Ms.biUnion Ps := by
   intro p hp; rw [mem_filter] at hp; obtain ⟨m, hm⟩ := rLeIff.mp hp.2; rw [mem_biUnion]
   refine ⟨m, ?_, mem_filter.mpr ⟨hp.1, hm⟩⟩
   rw [mem_Icc]; have hpM : (p : ℝ) <= (M : ℝ) := by exact_mod_cast (mem_range.mp hp.1).le
   have hp0 : (0 : ℝ) <= (p : ℝ) := Nat.cast_nonneg p; have habs := abs_le.mp hm
   have hm_lo : A <= (m : ℝ) := by
     dsimp only [A]; have h1 : -(q : ℝ) * θ <= (((p : ℤ) - q : ℤ) : ℝ) * θ := by push_cast; nlinarith
     linarith
   have hm_hi : (m : ℝ) <= B := by
     dsimp only [B]; have h1 : (((p : ℤ) - q : ℤ) : ℝ) * θ <= (M : ℝ) * θ - (q : ℝ) * θ := by push_cast; nlinarith
     linarith
   exact ⟨Int.ceil_le.mpr hm_lo, Int.le_floor.mpr hm_hi⟩
 have hPs_le : ∀ m : ℤ, ((Ps m).card : ℝ) <= 2 * δ / θ + 1 := by
   intro m; let lo : ℝ := (q : ℝ) + ((m : ℝ) - δ) / θ; let hi : ℝ := (q : ℝ) + ((m : ℝ) + δ) / θ
   have hlohi : lo <= hi := by
     dsimp only [lo, hi]; have : ((m : ℝ) - δ) / θ <= ((m : ℝ) + δ) / θ := div_le_div_of_nonneg_right (by linarith) hθ.le
     linarith
   have hCi : (Ps m).card <= (Icc ⌈lo⌉ ⌊hi⌋).card := by
     refine card_le_card_of_injOn (fun p : ℕ => (p : ℤ)) ?_ ?_
     · intro p hp; rw [mem_coe] at hp; rw [mem_filter] at hp; rw [mem_coe, mem_Icc]
       have habs := abs_le.mp hp.2
       have hlo : lo <= (p : ℝ) := by
         dsimp only [lo]; have h1 : (m : ℝ) - δ <= ((p : ℝ) - (q : ℝ)) * θ := by push_cast at habs; linarith
         have h2 : ((m : ℝ) - δ) / θ <= (p : ℝ) - (q : ℝ) := (div_le_iff₀ hθ).mpr h1; linarith
       have hhi : (p : ℝ) <= hi := by
         dsimp only [hi]; have h1 : ((p : ℝ) - (q : ℝ)) * θ <= (m : ℝ) + δ := by push_cast at habs; linarith
         have h2 : (p : ℝ) - (q : ℝ) <= ((m : ℝ) + δ) / θ := (le_div_iff₀ hθ).mpr h1; linarith
       exact ⟨Int.ceil_le.mpr (by exact_mod_cast hlo), Int.le_floor.mpr (by exact_mod_cast hhi)⟩
     · intro a _ b _ hab; exact Int.ofNat.inj hab
   calc ((Ps m).card : ℝ) <= ((Icc ⌈lo⌉ ⌊hi⌋).card : ℝ) := by exact_mod_cast hCi
     _ <= hi - lo + 1 := cIccL hlohi
     _ = 2 * δ / θ + 1 := by dsimp only [lo, hi]; field_simp [hθ.ne']; ring
 have hMs_le : (Ms.card : ℝ) <= (M : ℝ) * θ + 2 := by
   calc (Ms.card : ℝ) <= B - A + 1 := cIccL hAB
     _ = (M : ℝ) * θ + 2 * δ + 1 := by dsimp only [A, B]; ring
     _ <= (M : ℝ) * θ + 2 := by linarith
 have hcard1 : (((range M).filter (fun p : ℕ => rho ((((p : ℤ) - q : ℤ) : ℝ) * θ) <= δ)).card : ℝ) ≤
     ∑ m ∈ Ms, ((Ps m).card : ℝ) := by
   have hnat : ((range M).filter (fun p : ℕ => rho ((((p : ℤ) - q : ℤ) : ℝ) * θ) <= δ)).card ≤
       ∑ m ∈ Ms, (Ps m).card := (card_le_card hsub).trans card_biUnion_le
   exact_mod_cast hnat
 calc (((range M).filter (fun p : ℕ => rho ((((p : ℤ) - q : ℤ) : ℝ) * θ) <= δ)).card : ℝ)
     <= ∑ m ∈ Ms, ((Ps m).card : ℝ) := hcard1
   _ <= ∑ _m ∈ Ms, (2 * δ / θ + 1) := sum_le_sum fun m _ => hPs_le m
   _ = (Ms.card : ℝ) * (2 * δ / θ + 1) := by rw [sum_const, nsmul_eq_mul]
   _ <= ((M : ℝ) * θ + 2) * (2 * δ / θ + 1) := by
       apply mul_le_mul_of_nonneg_right hMs_le; positivity
lemma exStep {k : ℕ} (hk : 0 < k) (a : Fin k -> ℝ) (ha : ∀ j, 0 < a j)
   {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) : ∃ (τ : ℝ) (M : ℕ), 0 < τ ∧ 0 < M ∧ ∀ (j : Fin k) (q : ℤ), (((range M).filter (fun p : ℕ => rho ((((p : ℤ) - q : ℤ) : ℝ) * (τ * a j)) <= δ)).card : ℝ) ≤
         (M : ℝ) * (2 * δ + ε) := by
 classical
 let amax : ℝ := ∑ j : Fin k, a j; have hamax_pos : 0 < amax := sum_pos (fun j _ => ha j) ⟨⟨0, hk⟩, mem_univ _⟩; let τ : ℝ := ε / (2 * amax); have hτ_pos : 0 < τ := div_pos hε (by positivity)
 have hτa_le : ∀ j : Fin k, τ * a j <= ε / 2 := by
   intro j; have haj_le : a j <= amax := single_le_sum (fun l _ => (ha l).le) (mem_univ j); have : τ * a j <= τ * amax := mul_le_mul_of_nonneg_left haj_le hτ_pos.le
   calc τ * a j <= τ * amax := this
     _ = ε / 2 := by dsimp only [τ]; field_simp [hamax_pos.ne']
 obtain ⟨jmin, _, hjmin⟩ := exists_min_image (univ : Finset (Fin k)) a ⟨⟨0, hk⟩, mem_univ _⟩; have hamin_pos : 0 < a jmin := ha jmin; let M : ℕ := Nat.ceil ((4 * δ / (τ * a jmin) + 2) / (ε / 2)) + 1; have hM_pos : 0 < M := Nat.succ_pos _
 have hM_ge : (4 * δ / (τ * a jmin) + 2) / (ε / 2) <= (M : ℝ) := by
   have h1 := Nat.le_ceil ((4 * δ / (τ * a jmin) + 2) / (ε / 2)); push_cast [M]; linarith
 refine ⟨τ, M, hτ_pos, hM_pos, fun j q => ?_⟩
 have hθ_pos : 0 < τ * a j := mul_pos hτ_pos (ha j); have hbd := cBadLe hθ_pos hδ0 hδ1 q M; have hexpand : ((M : ℝ) * (τ * a j) + 2) * (2 * δ / (τ * a j) + 1) = (M : ℝ) * (2 * δ + τ * a j) + (4 * δ / (τ * a j) + 2) := by field_simp [hτ_pos.ne', (ha j).ne']; ring
 rw [hexpand] at hbd
 have h1 : 4 * δ / (τ * a j) <= 4 * δ / (τ * a jmin) := by
   apply div_le_div_of_nonneg_left (by positivity) (mul_pos hτ_pos hamin_pos)
   exact mul_le_mul_of_nonneg_left (hjmin j (mem_univ j)) hτ_pos.le
 have h2 : 4 * δ / (τ * a jmin) + 2 <= (M : ℝ) * (ε / 2) := (div_le_iff₀ (by linarith : 0 < ε / 2)).mp hM_ge
 have h3 : (M : ℝ) * (2 * δ + τ * a j) <= (M : ℝ) * (2 * δ + ε / 2) := mul_le_mul_of_nonneg_left (by linarith [hτa_le j]) (Nat.cast_nonneg M)
 linarith
lemma exT1 {k : ℕ} (hk : 0 < k) (a : Fin k -> ℝ)
   (ha : ∀ j, 0 < a j) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / (2 * (k : ℝ))) : ∃ t : ℝ, ∀ j : Fin k, δ < rho (t * a j) := by
 classical
 have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
 have hδ1 : δ < 1 / 2 := by
   have hk1 : (1 : ℝ) <= (k : ℝ) := by exact_mod_cast hk
   have : 1 / (2 * (k : ℝ)) <= 1 / 2 := by apply div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
   linarith
 have h2δ_lt : 2 * δ < 1 / (k : ℝ) := by
   have hmul : δ * (2 * (k : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hδ
   rw [lt_div_iff₀ hkR]; linarith
 let ε : ℝ := (1 / (k : ℝ) - 2 * δ) / 2; have hε : 0 < ε := by dsimp only [ε]; linarith
 obtain ⟨τ, M, _, hM_pos, hM_bd⟩ := exStep hk a ha hδ0 hδ1 hε
 by_contra hno
 push Not at hno
 have hcover : ∀ p ∈ range M, ∃ j : Fin k, rho ((((p : ℤ) - 0 : ℤ) : ℝ) * (τ * a j)) <= δ := by
   intro p _; obtain ⟨j, hj⟩ := hno ((p : ℝ) * τ)
   refine ⟨j, ?_⟩
   simpa [mul_assoc] using hj
 have hSge : (M : ℝ) ≤
     ∑ j : Fin k, (((range M).filter (fun p : ℕ => rho ((((p : ℤ) - 0 : ℤ) : ℝ) * (τ * a j)) <= δ)).card : ℝ) := by
   have hsub : range M ⊆ univ.biUnion (fun j : Fin k =>
         (range M).filter (fun p : ℕ => rho ((((p : ℤ) - 0 : ℤ) : ℝ) * (τ * a j)) <= δ)) := by
     intro p hp; obtain ⟨j, hj⟩ := hcover p hp; exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hp, hj⟩⟩
   have hnat : M <= ∑ j : Fin k, ((range M).filter (fun p : ℕ => rho ((((p : ℤ) - 0 : ℤ) : ℝ) * (τ * a j)) <= δ)).card := by
     calc M = (range M).card := (card_range M).symm
       _ <= _ := (card_le_card hsub).trans card_biUnion_le
   exact_mod_cast hnat
 have hSle : ∑ j : Fin k, (((range M).filter (fun p : ℕ => rho ((((p : ℤ) - 0 : ℤ) : ℝ) * (τ * a j)) <= δ)).card : ℝ) ≤
     (k : ℝ) * ((M : ℝ) * (2 * δ + ε)) := by
   calc _ <= ∑ _j : Fin k, (M : ℝ) * (2 * δ + ε) := sum_le_sum fun j _ => hM_bd j 0
     _ = (k : ℝ) * ((M : ℝ) * (2 * δ + ε)) := by simp
 have hlt1 : (k : ℝ) * (2 * δ + ε) < 1 := by
   have h1 : 2 * δ + ε < 1 / (k : ℝ) := by dsimp only [ε]; linarith
   have h2 : (2 * δ + ε) * (k : ℝ) < 1 := (lt_div_iff₀ hkR).mp h1; linarith
 have hM_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
 have hstrict : (k : ℝ) * ((M : ℝ) * (2 * δ + ε)) < (M : ℝ) := by
   have : (M : ℝ) * ((k : ℝ) * (2 * δ + ε)) < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hlt1 hM_R; linarith
 linarith
lemma cBox {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
   (hNδ : 1 <= (N : ℝ) * δ) (x : ℝ) : (N : ℝ) * δ - 1 ≤
     (((univ : Finset (Fin N)).filter
       (fun j => rho (x - (j.val : ℝ) / (N : ℝ)) <= δ / 2)).card : ℝ) ∧ (((univ : Finset (Fin N)).filter
       (fun j => rho (x - (j.val : ℝ) / (N : ℝ)) <= δ / 2)).card : ℝ) ≤
     (N : ℝ) * δ + 1 := by
 classical
 have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hNZ : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN; let lo : ℝ := (N : ℝ) * x - (N : ℝ) * δ / 2; let hi : ℝ := (N : ℝ) * x + (N : ℝ) * δ / 2; let I : Finset ℤ := Icc ⌈lo⌉ ⌊hi⌋; let G : Finset (Fin N) := univ.filter (fun j : Fin N => rho (x - (j.val : ℝ) / (N : ℝ)) <= δ / 2)
 have hCe : G.card = I.card := by
   symm
   refine card_bij (fun m _ => (⟨(m % (N : ℤ)).toNat, by
     have h0 : 0 <= m % (N : ℤ) := Int.emod_nonneg m hNZ.ne'; have hlt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m hNZ
     omega⟩ : Fin N)) ?_ ?_ ?_
   · intro m hm; rw [mem_Icc] at hm; rw [mem_filter]
     refine ⟨mem_univ _, ?_⟩
     have hlo : lo <= (m : ℝ) := (Int.le_ceil lo).trans (Int.cast_le.mpr hm.1); have hhi : (m : ℝ) <= hi := (Int.cast_le.mpr hm.2).trans (Int.floor_le hi); have hmod_nn : 0 <= m % (N : ℤ) := Int.emod_nonneg m hNZ.ne'; have hmod_eq : ((m % (N : ℤ)).toNat : ℝ) = ((m % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmod_nn
     have hdiv : (m : ℝ) = ((m / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) + ((m % (N : ℤ) : ℤ) : ℝ) := by
       have h1 : m % (N : ℤ) + (N : ℤ) * (m / (N : ℤ)) = m := Int.emod_add_mul_ediv m (N : ℤ); have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1; push_cast at h2; linarith
     have hshift : x - ((m % (N : ℤ)).toNat : ℝ) / (N : ℝ) = (x - (m : ℝ) / (N : ℝ)) + ((m / (N : ℤ) : ℤ) : ℝ) := by
       rw [hmod_eq, hdiv]
       field_simp [hNR.ne']
       ring
     rw [hshift, rAddI]
     have habs : |x - (m : ℝ) / (N : ℝ)| <= δ / 2 := by
       rw [abs_le]; have h1 : -(N : ℝ) * δ / 2 <= (N : ℝ) * x - (m : ℝ) := by dsimp only [hi] at hhi; linarith
       have h2 : (N : ℝ) * x - (m : ℝ) <= (N : ℝ) * δ / 2 := by dsimp only [lo] at hlo; linarith
       constructor
       · have : -(δ / 2) * (N : ℝ) <= (x - (m : ℝ) / (N : ℝ)) * (N : ℝ) := by
           have heq : (x - (m : ℝ) / (N : ℝ)) * (N : ℝ) = (N : ℝ) * x - (m : ℝ) := by field_simp [hNR.ne']
           rw [heq]; linarith
         exact le_of_mul_le_mul_right this hNR
       · have : (x - (m : ℝ) / (N : ℝ)) * (N : ℝ) <= (δ / 2) * (N : ℝ) := by
           have heq : (x - (m : ℝ) / (N : ℝ)) * (N : ℝ) = (N : ℝ) * x - (m : ℝ) := by field_simp [hNR.ne']
           rw [heq]; linarith
         exact le_of_mul_le_mul_right this hNR
     exact (rLe0 _).trans habs
   · intro m₁ hm₁ m₂ hm₂ heq; rw [mem_Icc] at hm₁ hm₂
     have hlo1 : lo <= (m₁ : ℝ) := (Int.le_ceil lo).trans (Int.cast_le.mpr hm₁.1); have hhi1 : (m₁ : ℝ) <= hi := (Int.cast_le.mpr hm₁.2).trans (Int.floor_le hi); have hlo2 : lo <= (m₂ : ℝ) := (Int.le_ceil lo).trans (Int.cast_le.mpr hm₂.1); have hhi2 : (m₂ : ℝ) <= hi := (Int.cast_le.mpr hm₂.2).trans (Int.floor_le hi)
     have hdiff_lt : |(m₁ : ℝ) - (m₂ : ℝ)| < (N : ℝ) := by
       rw [abs_lt]; have hNδ_lt : (N : ℝ) * δ < (N : ℝ) := by nlinarith
       dsimp only [lo, hi] at hlo1 hhi1 hlo2 hhi2; constructor <;> linarith
     have hmod_eq : m₁ % (N : ℤ) = m₂ % (N : ℤ) := by
       have hval := congrArg Fin.val heq; dsimp only at hval; have h01 : 0 <= m₁ % (N : ℤ) := Int.emod_nonneg m₁ hNZ.ne'; have h02 : 0 <= m₂ % (N : ℤ) := Int.emod_nonneg m₂ hNZ.ne'; omega
     have hdvd : (N : ℤ) ∣ (m₁ - m₂) := Int.dvd_iff_emod_eq_zero.mpr (by
       rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
     obtain ⟨c, hc⟩ := hdvd
     have hc0 : c = 0 := by
       by_contra hcne
       have habs_c : (1 : ℝ) <= |(c : ℝ)| := by
         have : (1 : ℤ) <= |c| := Int.one_le_abs hcne; exact_mod_cast this
       have hmul : (N : ℝ) <= |(m₁ : ℝ) - (m₂ : ℝ)| := by
         have hcast : (m₁ : ℝ) - (m₂ : ℝ) = (N : ℝ) * (c : ℝ) := by exact_mod_cast hc
         rw [hcast, abs_mul, abs_of_pos hNR]; nlinarith
       linarith
     rw [hc0, mul_zero] at hc; omega
   · intro j hj; rw [mem_filter] at hj
     obtain ⟨k, hk⟩ := rLeIff.mp hj.2; let m : ℤ := k * (N : ℤ) + (j.val : ℤ)
     refine ⟨m, ?_, ?_⟩
     · rw [mem_Icc]
       have habs := abs_le.mp hk; have h1 : (x - (j.val : ℝ) / (N : ℝ) - (k : ℝ)) * (N : ℝ) = (N : ℝ) * x - (m : ℝ) := by dsimp only [m]; push_cast; field_simp [hNR.ne']; ring
       have hlo : lo <= (m : ℝ) := by
         dsimp only [lo]; have : (N : ℝ) * x - (m : ℝ) <= (δ / 2) * (N : ℝ) := by rw [← h1]; exact mul_le_mul_of_nonneg_right habs.2 hNR.le
         linarith
       have hhi : (m : ℝ) <= hi := by
         dsimp only [hi]; have : -(δ / 2) * (N : ℝ) <= (N : ℝ) * x - (m : ℝ) := by rw [← h1]; exact mul_le_mul_of_nonneg_right habs.1 hNR.le
         linarith
       exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩
     · apply Fin.ext
       dsimp only [m]; have hmod : (k * (N : ℤ) + (j.val : ℤ)) % (N : ℤ) = (j.val : ℤ) := by rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]; exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j.isLt)
       rw [hmod]
       simp
 have hdiff : hi - lo = (N : ℝ) * δ := by dsimp only [lo, hi]; ring
 rw [hCe]; constructor
 · have := cIccG (a := lo) (b := hi) (by linarith)
   linarith
 · have := cIccL (a := lo) (b := hi) (by linarith)
   linarith
lemma exT2a (N : ℕ) (hNpos : 0 < N) {δ ε : ℝ}
   (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hNδ : 1 <= (N : ℝ) * δ) (hε : 0 < ε)
   (hmargin : 10 * (10 * (2 * δ + ε) - 1) < 90 * ((δ - 1 / (N : ℝ)) ^ 4 / (δ + 1 / (N : ℝ)) ^ 2))
   (a : Fin 10 -> ℝ) (ha : ∀ j, 0 < a j) : ∃ t : ℝ, ∀ j : Fin 10, δ < rho (t * a j) := by
 classical
 have hδ1 : δ < 1 := by linarith
 have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
 have hδsub_nn : 0 <= δ - 1 / (N : ℝ) := by
   have : (1 : ℝ) / (N : ℝ) <= δ := (div_le_iff₀ hNR).mpr (by linarith)
   linarith
 obtain ⟨τ, M, _, hM_pos, hM_bd⟩ := exStep (k := 10) (by norm_num) a ha hδ0 hδ12 hε
 have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
 by_contra hno
 push Not at hno; let b : ℝ -> ℝ := fun x => if rho x <= δ / 2 then 1 else 0; let ind : ℝ -> ℝ := fun x => if rho x <= δ then 1 else 0
 let cN : ℝ -> ℝ -> ℝ := fun x y =>
   (1 / (N : ℝ)) * ∑ j : Fin N, b (x - (j.val : ℝ) / (N : ℝ)) * b (y - (j.val : ℝ) / (N : ℝ))
 have hbLo : ∀ x : ℝ, δ - 1 / (N : ℝ) ≤
     (1 / (N : ℝ)) * ∑ j : Fin N, b (x - (j.val : ℝ) / (N : ℝ)) := by
   intro x
   have hsum : ∑ j : Fin N, b (x - (j.val : ℝ) / (N : ℝ)) = (((univ : Finset (Fin N)).filter
         (fun j => rho (x - (j.val : ℝ) / (N : ℝ)) <= δ / 2)).card : ℝ) := by
     simp [b, sum_boole]
   rw [hsum]; have hlo := (cBox hNpos hδ0 hδ1 hNδ x).1; have : ((N : ℝ) * δ - 1) / (N : ℝ) = δ - 1 / (N : ℝ) := by field_simp [hNR.ne']
   rw [one_div_mul_eq_div, ← this]; exact div_le_div_of_nonneg_right hlo hNR.le
 have hbHi : ∀ x : ℝ, (1 / (N : ℝ)) * ∑ j : Fin N, b (x - (j.val : ℝ) / (N : ℝ)) <= δ + 1 / (N : ℝ) := by
   intro x
   have hsum : ∑ j : Fin N, b (x - (j.val : ℝ) / (N : ℝ)) = (((univ : Finset (Fin N)).filter
         (fun j => rho (x - (j.val : ℝ) / (N : ℝ)) <= δ / 2)).card : ℝ) := by
     simp [b, sum_boole]
   rw [hsum]; have hhi := (cBox hNpos hδ0 hδ1 hNδ x).2; have : ((N : ℝ) * δ + 1) / (N : ℝ) = δ + 1 / (N : ℝ) := by field_simp [hNR.ne']
   rw [one_div_mul_eq_div, ← this]; exact div_le_div_of_nonneg_right hhi hNR.le
 have hcNn : ∀ x y : ℝ, 0 <= cN x y := fun x y => by
   apply mul_nonneg (by positivity)
   exact sum_nonneg fun j _ => mul_nonneg (by dsimp [b]; split_ifs <;> norm_num)
     (by dsimp [b]; split_ifs <;> norm_num)
 have hcLe : ∀ x y : ℝ, cN x y <= (δ + 1 / (N : ℝ)) * ind (x - y) := by
   intro x y
   by_cases hxy : rho (x - y) <= δ
   · simp only [ind, hxy, ↓reduceIte, mul_one]
     have h1 : cN x y <= (1 / (N : ℝ)) * ∑ j : Fin N, b (x - (j.val : ℝ) / (N : ℝ)) := by
       apply mul_le_mul_of_nonneg_left _ (by positivity)
       refine sum_le_sum fun j _ => ?_
       have hb1 : 0 <= b (x - (j.val : ℝ) / (N : ℝ)) := by dsimp [b]; split_ifs <;> norm_num
       have hb2 : b (y - (j.val : ℝ) / (N : ℝ)) <= 1 := by dsimp [b]; split_ifs <;> norm_num
       nlinarith
     exact h1.trans (hbHi x)
   · simp only [ind, hxy, ↓reduceIte, mul_zero]
     have hzero : cN x y = 0 := by
       dsimp only [cN]; rw [mul_eq_zero]; right
       refine sum_eq_zero fun j _ => ?_
       dsimp only [b]
       split_ifs with h1 h2
       · exfalso
         apply hxy; have hsub : x - y = (x - (j.val : ℝ) / (N : ℝ)) + (-(y - (j.val : ℝ) / (N : ℝ))) := by ring
         rw [hsub]; have htri := rAddL (x - (j.val : ℝ) / (N : ℝ)) (-(y - (j.val : ℝ) / (N : ℝ))); rw [rNeg] at htri; linarith
       · ring
       · ring
       · ring
     linarith
 have hpLo : ∀ r s : Fin 10, (δ - 1 / (N : ℝ)) ^ 4 / (δ + 1 / (N : ℝ)) ^ 2 ≤
       (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a s)) := by
   intro r s
   let A : Fin N × Fin N -> ℝ := fun j =>
     (1 / (M : ℝ)) * ∑ p ∈ range M, b ((p : ℝ) * (τ * a r) - (j.1.val : ℝ) / (N : ℝ)) * b ((p : ℝ) * (τ * a s) - (j.2.val : ℝ) / (N : ℝ))
   have hsAL : ((N : ℝ) ^ 2) * (δ - 1 / (N : ℝ)) ^ 2 <= ∑ j : Fin N × Fin N, A j := by
     have hswap : ∑ j : Fin N × Fin N, A j = (1 / (M : ℝ)) * ∑ p ∈ range M, (∑ j₁ : Fin N, b ((p : ℝ) * (τ * a r) - (j₁.val : ℝ) / (N : ℝ))) * (∑ j₂ : Fin N, b ((p : ℝ) * (τ * a s) - (j₂.val : ℝ) / (N : ℝ))) := by
       dsimp only [A]; rw [← mul_sum, sum_comm]; congr 1
       refine sum_congr rfl fun p _ => ?_
       rw [Fintype.sum_prod_type, sum_mul_sum]
     rw [hswap]
     have htLo : ∀ p ∈ range M, (N : ℝ) ^ 2 * (δ - 1 / (N : ℝ)) ^ 2 ≤
           (∑ j₁ : Fin N, b ((p : ℝ) * (τ * a r) - (j₁.val : ℝ) / (N : ℝ))) * (∑ j₂ : Fin N, b ((p : ℝ) * (τ * a s) - (j₂.val : ℝ) / (N : ℝ))) := by
       intro p _; have h1 := hbLo ((p : ℝ) * (τ * a r)); have h2 := hbLo ((p : ℝ) * (τ * a s))
       have h1' : (N : ℝ) * (δ - 1 / (N : ℝ)) ≤
           ∑ j₁ : Fin N, b ((p : ℝ) * (τ * a r) - (j₁.val : ℝ) / (N : ℝ)) := by
         have hm := mul_le_mul_of_nonneg_left h1 hNR.le; rw [← mul_assoc, mul_one_div_cancel hNR.ne', one_mul] at hm; exact hm
       have h2' : (N : ℝ) * (δ - 1 / (N : ℝ)) ≤
           ∑ j₂ : Fin N, b ((p : ℝ) * (τ * a s) - (j₂.val : ℝ) / (N : ℝ)) := by
         have hm := mul_le_mul_of_nonneg_left h2 hNR.le; rw [← mul_assoc, mul_one_div_cancel hNR.ne', one_mul] at hm; exact hm
       have hnn : 0 <= (N : ℝ) * (δ - 1 / (N : ℝ)) := mul_nonneg hNR.le hδsub_nn; nlinarith
     have hSbd := sum_le_sum htLo; simp only [sum_const, card_range, nsmul_eq_mul] at hSbd; have hm := mul_le_mul_of_nonneg_left hSbd (by positivity : 0 <= 1 / (M : ℝ))
     rw [← mul_assoc, one_div_mul_cancel hMR.ne', one_mul] at hm; exact hm
   have hcs : (∑ j : Fin N × Fin N, A j) ^ 2 ≤
       ((univ : Finset (Fin N × Fin N)).card : ℝ) * ∑ j : Fin N × Fin N, (A j) ^ 2 := sq_sum_le_card_mul_sum_sq
   have hCp : ((univ : Finset (Fin N × Fin N)).card : ℝ) = (N : ℝ) ^ 2 := by simp [sq]
   rw [hCp] at hcs; have hsAn : 0 <= (N : ℝ) ^ 2 * (δ - 1 / (N : ℝ)) ^ 2 := by positivity
   have hsq_lo : ((N : ℝ) ^ 2 * (δ - 1 / (N : ℝ)) ^ 2) ^ 2 ≤
       (N : ℝ) ^ 2 * ∑ j : Fin N × Fin N, (A j) ^ 2 := by
     calc ((N : ℝ) ^ 2 * (δ - 1 / (N : ℝ)) ^ 2) ^ 2
         <= (∑ j : Fin N × Fin N, A j) ^ 2 := by nlinarith
       _ <= (N : ℝ) ^ 2 * ∑ j : Fin N × Fin N, (A j) ^ 2 := hcs
   have heSq : (1 / ((N : ℝ) ^ 2)) * ∑ j : Fin N × Fin N, (A j) ^ 2 = (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s)) := by
     have hA_sq : ∀ j : Fin N × Fin N, (A j) ^ 2 = (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, (b ((p : ℝ) * (τ * a r) - (j.1.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a r) - (j.1.val : ℝ) / (N : ℝ))) * (b ((p : ℝ) * (τ * a s) - (j.2.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a s) - (j.2.val : ℝ) / (N : ℝ))) := by
       intro j; dsimp only [A]; rw [mul_pow, one_div_pow, sq (∑ p ∈ range M, _), sum_mul_sum]; congr 1
       refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
     simp_rw [hA_sq, ← mul_sum]; rw [sum_comm]
     have hswap2 : ∑ p ∈ range M, ∑ j : Fin N × Fin N, ∑ q ∈ range M, (b ((p : ℝ) * (τ * a r) - (j.1.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a r) - (j.1.val : ℝ) / (N : ℝ))) * (b ((p : ℝ) * (τ * a s) - (j.2.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a s) - (j.2.val : ℝ) / (N : ℝ))) = ∑ p ∈ range M, ∑ q ∈ range M, (N : ℝ) ^ 2 * (cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s))) := by
       refine sum_congr rfl fun p _ => ?_
       rw [sum_comm]
       refine sum_congr rfl fun q _ => ?_
       rw [Fintype.sum_prod_type]; simp only []; rw [← sum_mul_sum]; dsimp only [cN]; have hN2 : (N : ℝ) ^ 2 * ((1 / (N : ℝ)) * (1 / (N : ℝ))) = 1 := by field_simp [hNR.ne']
       calc (∑ x : Fin N, b ((p : ℝ) * (τ * a r) - (x.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a r) - (x.val : ℝ) / (N : ℝ))) * (∑ y : Fin N, b ((p : ℝ) * (τ * a s) - (y.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a s) - (y.val : ℝ) / (N : ℝ)))
           = ((N : ℝ) ^ 2 * ((1 / (N : ℝ)) * (1 / (N : ℝ)))) * ((∑ x : Fin N, b ((p : ℝ) * (τ * a r) - (x.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a r) - (x.val : ℝ) / (N : ℝ))) * (∑ y : Fin N, b ((p : ℝ) * (τ * a s) - (y.val : ℝ) / (N : ℝ)) * b ((q : ℝ) * (τ * a s) - (y.val : ℝ) / (N : ℝ)))) := by rw [hN2, one_mul]
         _ = _ := by ring
     rw [hswap2]; simp_rw [← mul_sum]; have hN2c : (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 = 1 := by field_simp [hNR.ne']
     calc (1 / (N : ℝ) ^ 2) * ((1 / (M : ℝ) ^ 2) * ((N : ℝ) ^ 2 * ∑ p ∈ range M, ∑ q ∈ range M, cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s))))
         = ((1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2) * ((1 / (M : ℝ) ^ 2) * ∑ p ∈ range M, ∑ q ∈ range M, cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s))) := by ring
       _ = _ := by rw [hN2c, one_mul]
   have hcLo : (δ - 1 / (N : ℝ)) ^ 4 ≤
       (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s)) := by
     rw [← heSq]; have h1 : (N : ℝ) ^ 4 * (δ - 1 / (N : ℝ)) ^ 4 <= (N : ℝ) ^ 2 * ∑ j : Fin N × Fin N, (A j) ^ 2 := by linarith [show ((N : ℝ) ^ 2 * (δ - 1 / (N : ℝ)) ^ 2) ^ 2 = (N : ℝ) ^ 4 * (δ - 1 / (N : ℝ)) ^ 4 by ring]
     have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 <= 1 / ((N : ℝ) ^ 4))
     have hN4a : (1 / (N : ℝ) ^ 4) * ((N : ℝ) ^ 4 * (δ - 1 / (N : ℝ)) ^ 4) = (δ - 1 / (N : ℝ)) ^ 4 := by field_simp [hNR.ne']
     have hN4b : (1 / (N : ℝ) ^ 4) * ((N : ℝ) ^ 2 * ∑ j : Fin N × Fin N, (A j) ^ 2) = (1 / (N : ℝ) ^ 2) * ∑ j : Fin N × Fin N, (A j) ^ 2 := by field_simp [hNR.ne']
     linarith
   have hcHi : (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s)) ≤
       (δ + 1 / (N : ℝ)) ^ 2 * ((1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a s))) := by
     rw [← mul_assoc, mul_comm ((δ + 1 / (N : ℝ)) ^ 2), mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
     rw [mul_sum]
     refine sum_le_sum fun p _ => ?_
     rw [mul_sum]
     refine sum_le_sum fun q _ => ?_
     have hr := hcLe ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)); have hs := hcLe ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s)); have heqr : (p : ℝ) * (τ * a r) - (q : ℝ) * (τ * a r) = ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) := by push_cast; ring
     have heqs : (p : ℝ) * (τ * a s) - (q : ℝ) * (τ * a s) = ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a s)) := by push_cast; ring
     rw [heqr] at hr; rw [heqs] at hs; have hnn2 := hcNn ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s)); have hnn3 : 0 <= (δ + 1 / (N : ℝ)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) := by apply mul_nonneg (by positivity); dsimp [ind]; split_ifs <;> norm_num
     calc cN ((p : ℝ) * (τ * a r)) ((q : ℝ) * (τ * a r)) * cN ((p : ℝ) * (τ * a s)) ((q : ℝ) * (τ * a s))
         <= ((δ + 1 / (N : ℝ)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) * ((δ + 1 / (N : ℝ)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a s))) := mul_le_mul hr hs hnn2 hnn3
       _ = (δ + 1 / (N : ℝ)) ^ 2 * (ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a s))) := by ring
   have hden_pos : 0 < (δ + 1 / (N : ℝ)) ^ 2 := by positivity
   exact (div_le_iff₀' hden_pos).mpr (hcLo.trans hcHi)
 let Pairs : Finset (Fin 10 × Fin 10) := univ.filter (fun p => p.1 ≠ p.2)
 have hPc : (Pairs.card : ℝ) = 90 := by
   have : Pairs.card = 90 := by decide
   exact_mod_cast this
 have hLHS : 90 * ((δ - 1 / (N : ℝ)) ^ 4 / (δ + 1 / (N : ℝ)) ^ 2) ≤
     (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, ∑ rs ∈ Pairs, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.1)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.2)) := by
   have h1 : ∑ rs ∈ Pairs, ((δ - 1 / (N : ℝ)) ^ 4 / (δ + 1 / (N : ℝ)) ^ 2) ≤
       ∑ rs ∈ Pairs, (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.1)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.2)) := sum_le_sum fun rs _ => hpLo rs.1 rs.2
   rw [sum_const, nsmul_eq_mul, hPc, ← mul_sum] at h1
   refine h1.trans_eq ?_
   apply congrArg (fun x => (1 / ((M : ℝ) ^ 2)) * x); rw [sum_comm]
   refine sum_congr rfl fun p _ => sum_comm
 have hptw : ∀ p q : ℕ, ∑ rs ∈ Pairs, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.1)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.2)) ≤
       10 * ((∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - 1) := by
   intro p q; let f : Fin 10 -> ℝ := fun r => ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)); let n : ℝ := ∑ r : Fin 10, f r
   have hf_sq : ∀ r : Fin 10, (f r) ^ 2 = f r := fun r => by
     dsimp only [f, ind]; split_ifs <;> norm_num
   have hpairs_eq : ∑ rs ∈ Pairs, f rs.1 * f rs.2 = n * (n - 1) := by
     have hall : ∑ rs : Fin 10 × Fin 10, f rs.1 * f rs.2 = n ^ 2 := by rw [Fintype.sum_prod_type, sq, sum_mul_sum]
     have hsplit := (sum_filter_add_sum_filter_not (univ : Finset (Fin 10 × Fin 10))
       (fun rs => rs.1 ≠ rs.2) (fun rs => f rs.1 * f rs.2)).symm
     have hdiag : ∑ rs ∈ univ.filter (fun rs : Fin 10 × Fin 10 => ¬ rs.1 ≠ rs.2), f rs.1 * f rs.2 = n := by
       have hflt : univ.filter (fun rs : Fin 10 × Fin 10 => ¬ rs.1 ≠ rs.2) = univ.image (fun r : Fin 10 => (r, r)) := by
         ext ⟨r, s⟩; simp only [mem_filter, mem_univ, true_and, not_not, mem_image, Prod.mk.injEq]; exact ⟨fun h => ⟨r, rfl, h⟩, by rintro ⟨t, rfl, rfl⟩; rfl⟩
       rw [hflt, sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
       refine sum_congr rfl fun r _ => ?_
       rw [← sq, hf_sq r]
     dsimp only [Pairs]; linarith
   have hn_ge : 1 <= n := by
     obtain ⟨r₀, hr₀⟩ := hno ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * τ)
     have hfr₀ : f r₀ = 1 := by
       dsimp only [f, ind]; have heq : (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r₀) = ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * τ) * a r₀ := by ring
       rw [heq]; simp only [hr₀, ↓reduceIte]
     have hle := single_le_sum (f := f) (fun r _ => by dsimp [f, ind]; split_ifs <;> norm_num)
       (mem_univ r₀)
     linarith
   have hn_le : n <= 10 := by
     have hle : ∑ r : Fin 10, f r <= ∑ _r : Fin 10, (1 : ℝ) := sum_le_sum fun r _ => by dsimp [f, ind]; split_ifs <;> norm_num
     simpa using hle
   rw [hpairs_eq]; exact mul_le_mul_of_nonneg_right hn_le (by linarith)
 have hRHS : (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, ∑ rs ∈ Pairs, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.1)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.2)) ≤
     10 * (10 * (2 * δ + ε) - 1) := by
   have h1 : (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, ∑ rs ∈ Pairs, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.1)) * ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a rs.2)) ≤
       (1 / ((M : ℝ) ^ 2)) * ∑ p ∈ range M, ∑ q ∈ range M, 10 * ((∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - 1) := by
     apply mul_le_mul_of_nonneg_left _ (by positivity)
     exact sum_le_sum fun p _ => sum_le_sum fun q _ => hptw p q
   have h2 : ∑ p ∈ range M, ∑ q ∈ range M, 10 * ((∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - 1) = 10 * ((∑ r : Fin 10, ∑ q ∈ range M, ∑ p ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - (M : ℝ) ^ 2) := by
     have hfactor : ∑ p ∈ range M, ∑ q ∈ range M, 10 * ((∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - 1) = 10 * ∑ p ∈ range M, ∑ q ∈ range M, ((∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - 1) := by simp_rw [← mul_sum]
     rw [hfactor]; congr 1; have hsub_sum : ∑ p ∈ range M, ∑ q ∈ range M, ((∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - 1) = (∑ p ∈ range M, ∑ q ∈ range M, ∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - (M : ℝ) ^ 2 := by simp_rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sq]
     rw [hsub_sum]; congr 1; rw [sum_comm]
     have hswap : ∑ q ∈ range M, ∑ p ∈ range M, ∑ r : Fin 10, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) = ∑ r : Fin 10, ∑ q ∈ range M, ∑ p ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) := by
       trans (∑ q ∈ range M, ∑ r : Fin 10, ∑ p ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)))
       · refine sum_congr rfl fun q _ => sum_comm
       · exact sum_comm
     exact hswap
   have h3 : ∑ r : Fin 10, ∑ q ∈ range M, ∑ p ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) ≤
       10 * ((M : ℝ) ^ 2 * (2 * δ + ε)) := by
     calc _ <= ∑ _r : Fin 10, ∑ _q ∈ range M, (M : ℝ) * (2 * δ + ε) := by
           refine sum_le_sum fun r _ => sum_le_sum fun q _ => ?_
           have hSeq : ∑ p ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) = (((range M).filter
                 (fun p : ℕ => rho ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r)) <= δ)).card : ℝ) := by
             simp [ind, sum_boole]
           rw [hSeq]; exact hM_bd r (q : ℤ)
       _ = 10 * ((M : ℝ) ^ 2 * (2 * δ + ε)) := by
           simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
   rw [h2] at h1
   have h4 : (1 / ((M : ℝ) ^ 2)) * (10 * ((∑ r : Fin 10, ∑ q ∈ range M, ∑ p ∈ range M, ind ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (τ * a r))) - (M : ℝ) ^ 2)) ≤
       (1 / ((M : ℝ) ^ 2)) * (10 * (10 * ((M : ℝ) ^ 2 * (2 * δ + ε)) - (M : ℝ) ^ 2)) := by
     apply mul_le_mul_of_nonneg_left _ (by positivity)
     linarith
   have h5 : (1 / ((M : ℝ) ^ 2)) * (10 * (10 * ((M : ℝ) ^ 2 * (2 * δ + ε)) - (M : ℝ) ^ 2)) = 10 * (10 * (2 * δ + ε) - 1) := by field_simp [hMR.ne']
   linarith
 have hcontra : 90 * ((δ - 1 / (N : ℝ)) ^ 4 / (δ + 1 / (N : ℝ)) ^ 2) ≤
     10 * (10 * (2 * δ + ε) - 1) := hLHS.trans hRHS
 linarith
lemma exT2 (a : Fin 10 -> ℝ) (ha : ∀ j, 0 < a j) : ∃ t : ℝ, ∀ j : Fin 10, (511 : ℝ) / 10000 < rho (t * a j) := exT2a 100000 (by norm_num) (δ := 511 / 10000) (ε := 1 / 10000)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a ha
def tT (y : R19) : T19 := fun i => (y i : AddCircle (1 : ℝ))
lemma tTa (x y : R19) : tT (x + y) = tT x + tT y := by ext i; rfl
lemma tTs (x y : R19) : tT (x - y) = tT x - tT y := by ext i; rfl
lemma ntTa (y : R19) (i : F19) : rho (y i) <= ‖tT y‖ := by rw [rNorm]; exact norm_le_pi_norm (tT y) i
lemma ntTl {y : R19} {c : ℝ} (hc : 0 <= c)
   (h : ∀ i : F19, rho (y i) <= c) : ‖tT y‖ <= c := by
 rw [pi_norm_le_iff_of_nonneg hc]; intro i; change ‖(y i : AddCircle (1 : ℝ))‖ <= c; rw [← rNorm]; exact h i
lemma mFT (h : Z19) (y : R19) : mFourier h (tT y) = Complex.exp (2 * Real.pi * Complex.I * (dR (zR h) y : ℂ)) := by
 simp only [mFourier, ContinuousMap.coe_mk, tT, fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum, dR, zR, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, mul_sum]; congr 1
 refine sum_congr rfl fun i _ => by ring
lemma mF1 {h : Z19} {y : R19}
   {n : ℤ} (hn : dR (zR h) y = (n : ℝ)) : mFourier h (tT y) = 1 := by
 rw [mFT, hn, Complex.ofReal_intCast, Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩
lemma expNe1 {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| <= 1 / 2) : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ≠ 1 := by
 intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
 have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
   refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
   exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 have hθnC : (θ : ℂ) = (n : ℂ) := by
   have : (2 * Real.pi * Complex.I : ℂ) * (θ : ℂ) = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
     calc (2 * Real.pi * Complex.I : ℂ) * (θ : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I : ℂ) := hn
       _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := mul_comm _ _
   exact mul_left_cancel₀ h2pi this
 have hθn : θ = (n : ℝ) := by
   have := congrArg Complex.re hθnC; simpa using this
 have hn0 : n ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hθn; rw [hθn, abs_zero] at hθ0; exact lt_irrefl 0 hθ0
 have hn1 : (1 : ℝ) <= |(n : ℝ)| := by
   have : (1 : ℤ) <= |n| := Int.one_le_abs hn0; exact_mod_cast this
 rw [← hθn] at hn1; linarith
lemma nsExp {z : ℂ} (hz1 : z ≠ 1) (hznorm : ‖z‖ = 1) (N : ℕ) : ‖∑ n ∈ range N, z ^ n‖ <= 2 / ‖z - 1‖ := by
 rw [geom_sum_eq hz1, norm_div]; apply div_le_div_of_nonneg_right _ (norm_nonneg _)
 calc ‖z ^ N - 1‖ <= ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
   _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
   _ = 2 := by rw [hznorm, one_pow]; norm_num
lemma exReal (v x : R19)
   (hL : ∀ h : Z19, inL v h -> ∃ n : ℤ, dR (zR h) x = (n : ℝ))
   {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ t : ℝ, ∀ i : F19, rho (t * v i - x i) < r₀ := by
 classical
 by_contra hno
 push Not at hno
 have hdist : ∀ t : ℝ, r₀ <= ‖tT (t • v) - tT x‖ := by
   intro t; obtain ⟨i, hi⟩ := hno t; have hsub : tT (t • v) - tT x = tT (t • v - x) := (tTs _ _).symm; rw [hsub]; exact hi.trans (by simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using ntTa (t • v - x) i)
 let g : C(T19, ℂ) := {
   toFun := fun y => ((max (0 : ℝ) (1 - ‖y‖ / r₀) : ℝ) : ℂ)
   continuous_toFun := by fun_prop
 }
 let f : C(T19, ℂ) := {
   toFun := fun y => g (y - tT x)
   continuous_toFun := g.continuous.comp (continuous_id.sub continuous_const)
 }
 have hf0 : ∀ t : ℝ, f (tT (t • v)) = 0 := by
   intro t; dsimp only [f, g, ContinuousMap.coe_mk]; have h1 : 1 <= ‖tT (t • v) - tT x‖ / r₀ := (one_le_div hr₀).mpr (hdist t); have h2 : max (0 : ℝ) (1 - ‖tT (t • v) - tT x‖ / r₀) = 0 := max_eq_left (by linarith)
   rw [h2, Complex.ofReal_zero]
 have hgNn : ∀ y : T19, 0 <= (g y).re := fun y => by
   dsimp only [g, ContinuousMap.coe_mk]; rw [Complex.ofReal_re]; exact le_max_left _ _
 have hgHf : ∀ y : T19, ‖y‖ <= r₀ / 2 -> (1 / 2 : ℝ) <= (g y).re := by
   intro y hy; dsimp only [g, ContinuousMap.coe_mk]; rw [Complex.ofReal_re]; have h1 : ‖y‖ / r₀ <= 1 / 2 := (div_le_iff₀ hr₀).mpr (by linarith)
   exact le_trans (by linarith) (le_max_right _ _)
 let H : Set (T19) := closure (Set.range (fun t : ℝ => tT (t • v))); have hHc : IsCompact H := isClosed_closure.isCompact
 have hHv : H ⊆ ⋃ t : ℝ, Metric.ball (tT (t • v)) (r₀ / 4) := by
   intro y hy; rw [Metric.mem_closure_iff] at hy; obtain ⟨z, ⟨t, rfl⟩, hzt⟩ := hy (r₀ / 4) (by linarith)
   exact Set.mem_iUnion.mpr ⟨t, by simpa [Metric.mem_ball, dist_comm] using hzt⟩
 obtain ⟨S, hSv⟩ := hHc.elim_finite_subcover
   (fun t : ℝ => Metric.ball (tT (t • v)) (r₀ / 4))
   (fun _ => Metric.isOpen_ball) hHv
 let R : ℝ := max 1 (S.sup' (by
   by_cases hSe : S.Nonempty
   · exact hSe
   · exfalso; rw [not_nonempty_iff_eq_empty] at hSe; rw [hSe] at hSv
     have h0 : tT ((0 : ℝ) • v) ∈ H := subset_closure ⟨0, rfl⟩; have := hSv h0
     simp at this) (fun s => |s|))
 have hR_ge1 : 1 <= R := le_max_left _ _
 have hR_bd : ∀ s ∈ S, |s| <= R := fun s hs =>
   le_trans (le_sup' (f := fun s : ℝ => |s|) hs) (le_max_right _ _)
 let Vnorm : ℝ := 1 + ∑ i : F19, |v i|
 have hVp : 0 < Vnorm := by
   dsimp only [Vnorm]; have : 0 <= ∑ i : F19, |v i| := sum_nonneg fun i _ => abs_nonneg _; linarith
 let η : ℝ := r₀ / (4 * Vnorm); have hη_pos : 0 < η := div_pos hr₀ (by positivity)
 have hSm : ∀ u : ℝ, |u| <= η -> ‖tT (u • v)‖ <= r₀ / 4 := by
   intro u hu; apply ntTl (by linarith)
   intro i
   calc rho (u * v i) <= |u * v i| := rLe0 _
     _ = |u| * |v i| := abs_mul _ _
     _ <= η * Vnorm := by
       have hvi : |v i| <= Vnorm := by
         dsimp only [Vnorm]
         have := single_le_sum (f := fun j : F19 => |v j|) (fun j _ => abs_nonneg _)
           (mem_univ i)
         linarith
       exact mul_le_mul hu hvi (abs_nonneg _) hη_pos.le
     _ = r₀ / 4 := by dsimp only [η]; field_simp [hVp.ne']
 let L₀ : ℝ := 2 * (R + η); have hLp : 0 < L₀ := by dsimp only [L₀]; linarith
 have hBG : ∀ j : ℕ, ∃ a : ℝ, (j : ℝ) * L₀ <= a ∧ a + 2 * η <= ((j + 1 : ℕ) : ℝ) * L₀ ∧ ∀ u : ℝ, a <= u -> u <= a + 2 * η -> (1 / 2 : ℝ) <= (g (tT (u • v))).re := by
   intro j; let tmid : ℝ := (j : ℝ) * L₀ + (R + η); have htmid_mem : tT (tmid • v) ∈ H := subset_closure ⟨tmid, rfl⟩; have hcov := hSv htmid_mem; simp only [Set.mem_iUnion, exists_prop] at hcov; obtain ⟨s, hsS, hsball⟩ := hcov
   have hdist_s : ‖tT ((tmid - s) • v)‖ < r₀ / 4 := by
     rw [Metric.mem_ball, dist_eq_norm] at hsball; have hsub_eq : tT (tmid • v) - tT (s • v) = tT ((tmid - s) • v) := by rw [← tTs, sub_smul]
     rwa [← hsub_eq]
   have hs_abs : |s| <= R := hR_bd s hsS; have hs_le : -R <= s ∧ s <= R := abs_le.mp hs_abs
   refine ⟨tmid - s - η, ?_, ?_, ?_⟩
   · dsimp only [tmid]; linarith
   · dsimp only [tmid, L₀]; push_cast; linarith
   · intro u hu1 hu2
     apply hgHf; let δu : ℝ := u - (tmid - s); have hδu : |δu| <= η := abs_le.mpr ⟨by linarith, by linarith⟩
     have hdecomp : tT (u • v) = tT ((tmid - s) • v) + tT (δu • v) := by rw [← tTa, ← add_smul]; congr 1; dsimp only [δu]; ring_nf
     rw [hdecomp]
     calc ‖tT ((tmid - s) • v) + tT (δu • v)‖
         <= ‖tT ((tmid - s) • v)‖ + ‖tT (δu • v)‖ := norm_add_le _ _
       _ <= r₀ / 4 + r₀ / 4 := add_le_add hdist_s.le (hSm δu hδu)
       _ = r₀ / 2 := by ring
 let δ₀ : ℝ := η / (4 * L₀); have hdp : 0 < δ₀ := div_pos hη_pos (by positivity)
 let ε : ℝ := δ₀ / 3; have hep : 0 < ε := by dsimp only [ε]; linarith
 have hfCl : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := F19))) : Set C(T19, ℂ)) := by
   have htop := span_mFourier_closure_eq_top (d := F19); have hmem : f ∈ (Submodule.span ℂ (Set.range (mFourier (d := F19)))).topologicalClosure := by rw [htop]; trivial
   exact hmem
 obtain ⟨P, hPs, hPf⟩ := Metric.mem_closure_iff.mp hfCl ε hep; rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hPs; obtain ⟨c, hP_eq⟩ := hPs; let F : Finset (Z19) := c.support
 have hPe : ∀ y : T19, P y = ∑ h ∈ F, c h * mFourier h y := by
   intro y; rw [← hP_eq]; simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, F]
 have hPp : ∀ y : T19, ‖P y - f y‖ < ε := by
   intro y; have hle : ‖(P - f) y‖ <= ‖P - f‖ := ContinuousMap.norm_coe_le_norm (P - f) y; have hlt : ‖P - f‖ < ε := by rw [norm_sub_rev, ← dist_eq_norm]; exact hPf
   exact lt_of_le_of_lt hle hlt
 let Sdot : ℝ := 1 + ∑ h ∈ F, |dR (zR h) v|
 have hSp : 0 < Sdot := by
   dsimp only [Sdot]; have : 0 <= ∑ h ∈ F, |dR (zR h) v| := sum_nonneg fun h _ => abs_nonneg _; linarith
 let α : ℝ := min (η / 2) (1 / (2 * Sdot)); have hap : 0 < α := lt_min (by linarith) (div_pos one_pos (by positivity))
 have ha2 : α <= η / 2 := min_le_left _ _
 have har : ∀ h ∈ F, ¬ inL v h →
     mFourier h (tT (α • v)) ≠ 1 := by
   intro h hhF hnotL; rw [mFT, dRsmr]; have hdot_ne : dR (zR h) v ≠ 0 := hnotL; have hθ0 : 0 < |α * dR (zR h) v| := by rw [abs_mul, abs_of_pos hap]; exact mul_pos hap (abs_pos.mpr hdot_ne)
   have hθ1 : |α * dR (zR h) v| <= 1 / 2 := by
     rw [abs_mul, abs_of_pos hap]; have hα_le2 : α <= 1 / (2 * Sdot) := min_le_right _ _
     have hdot_le : |dR (zR h) v| <= Sdot := by
       dsimp only [Sdot]
       have := single_le_sum (f := fun g : Z19 => |dR (zR g) v|)
         (fun g _ => abs_nonneg _) hhF
       linarith
     calc α * |dR (zR h) v| <= (1 / (2 * Sdot)) * Sdot := mul_le_mul hα_le2 hdot_le (abs_nonneg _) (by positivity)
       _ = 1 / 2 := by field_simp [hSp.ne']
   exact expNe1 hθ0 hθ1
 let FL : Finset (Z19) := F.filter (fun h => inL v h); let FnonL : Finset (Z19) := F.filter (fun h => ¬ inL v h); let SL : ℂ := ∑ h ∈ FL, c h; let Cerr : ℝ := ∑ h ∈ FnonL, ‖c h‖ * (2 / ‖mFourier h (tT (α • v)) - 1‖)
 have hCnn : 0 <= Cerr := sum_nonneg fun h _ =>
   mul_nonneg (norm_nonneg _) (div_nonneg (by norm_num) (norm_nonneg _))
 let k : ℕ := max 1 (Nat.ceil ((Cerr / (ε / 3)) * (α / L₀)) + 1); have hk_ge1 : 1 <= k := le_max_left _ _; have hk_pos : 0 < k := by omega
 let N : ℕ := Nat.ceil ((k : ℝ) * L₀ / α) + 1
 have hNgt : (k : ℝ) * L₀ / α < (N : ℝ) := by
   have h1 := Nat.le_ceil ((k : ℝ) * L₀ / α); push_cast [N]; linarith
 have hN_pos : 0 < N := Nat.succ_pos _; have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
 have hNle : (N : ℝ) <= 2 * (k : ℝ) * L₀ / α := by
   have hlt : (Nat.ceil ((k : ℝ) * L₀ / α) : ℝ) < (k : ℝ) * L₀ / α + 1 := Nat.ceil_lt_add_one (by positivity)
   have hN_lt : (N : ℝ) < (k : ℝ) * L₀ / α + 2 := by push_cast [N]; linarith
   have hge2 : 2 <= (k : ℝ) * L₀ / α := by
     rw [le_div_iff₀ hap]; have hk1 : (1 : ℝ) <= (k : ℝ) := by exact_mod_cast hk_ge1
     have hL₀_ge : 4 * α <= L₀ := by dsimp only [L₀]; linarith
     nlinarith
   have h2eq : 2 * ((k : ℝ) * L₀ / α) = 2 * (k : ℝ) * L₀ / α := by ring
   linarith
 have hCdl : Cerr / (N : ℝ) < ε / 3 := by
   have hk_gt : (Cerr / (ε / 3)) * (α / L₀) < (k : ℝ) := by
     have h1 : Nat.ceil ((Cerr / (ε / 3)) * (α / L₀)) < k := by
       have := le_max_right 1 (Nat.ceil ((Cerr / (ε / 3)) * (α / L₀)) + 1); omega
     have h2 := Nat.le_ceil ((Cerr / (ε / 3)) * (α / L₀)); have h3 : (Nat.ceil ((Cerr / (ε / 3)) * (α / L₀)) : ℝ) < (k : ℝ) := by exact_mod_cast h1
     linarith
   have hN_gt : Cerr / (ε / 3) < (N : ℝ) := by
     have hmul : Cerr / (ε / 3) < (k : ℝ) * L₀ / α := by
       have h1 := mul_lt_mul_of_pos_right hk_gt (div_pos hLp hap); have h2 : (Cerr / (ε / 3)) * (α / L₀) * (L₀ / α) = Cerr / (ε / 3) := by field_simp [hap.ne', hLp.ne']
       have h3 : (k : ℝ) * (L₀ / α) = (k : ℝ) * L₀ / α := by ring
       linarith
     linarith
   have hmul2 : Cerr < (N : ℝ) * (ε / 3) := by
     have := (div_lt_iff₀ (by linarith : 0 < ε / 3)).mp hN_gt
     linarith
   exact (div_lt_iff₀ hNR).mpr (by linarith)
 have hgAv : δ₀ <= (1 / (N : ℝ)) * ∑ n ∈ range N, (g (tT (((n : ℝ) * α) • v))).re := by
   choose a ha_lo ha_hi ha_good using hBG
   let B : ℕ -> Finset ℕ := fun j =>
     (range N).filter (fun n : ℕ => a j <= (n : ℝ) * α ∧ (n : ℝ) * α <= a j + (3 / 2) * η)
   have hBc : ∀ j ∈ range k, η / α <= ((B j).card : ℝ) := by
     intro j hj; have hjk : j < k := mem_range.mp hj; let lo : ℝ := a j / α; let hi : ℝ := (a j + (3 / 2) * η) / α; have hde : hi - lo = (3 / 2) * (η / α) := by dsimp only [lo, hi]; field_simp [hap.ne']; ring
     have he2 : 2 <= η / α := (le_div_iff₀ hap).mpr (by linarith)
     have hIg : η / α <= ((Icc ⌈lo⌉ ⌊hi⌋).card : ℝ) := by
       have hge := cIccG (a := lo) (b := hi) (by linarith)
       linarith
     have hinj : (Icc ⌈lo⌉ ⌊hi⌋).card <= (B j).card := by
       refine card_le_card_of_injOn (fun m : ℤ => m.toNat) ?_ ?_
       · intro m hm; rw [mem_coe, mem_Icc] at hm
         have hm_lo : lo <= (m : ℝ) := (Int.le_ceil lo).trans (Int.cast_le.mpr hm.1); have hm_hi : (m : ℝ) <= hi := (Int.cast_le.mpr hm.2).trans (Int.floor_le hi)
         have haj_nn : 0 <= a j := by
           have : (0 : ℝ) <= (j : ℝ) * L₀ := mul_nonneg (Nat.cast_nonneg j) hLp.le; linarith [ha_lo j]
         have hm_nn : (0 : ℝ) <= (m : ℝ) := le_trans (div_nonneg haj_nn hap.le) hm_lo; have hm_nnZ : 0 <= m := by exact_mod_cast hm_nn
         have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nnZ
         have hma1 : a j <= (m.toNat : ℝ) * α := by rw [hm_cast]; exact (div_le_iff₀ hap).mp hm_lo
         have hma2 : (m.toNat : ℝ) * α <= a j + (3 / 2) * η := by rw [hm_cast]; exact (le_div_iff₀ hap).mp hm_hi
         have hm_ltN : m.toNat < N := by
           have h1 : (m.toNat : ℝ) * α <= ((j + 1 : ℕ) : ℝ) * L₀ := by linarith [ha_hi j]
           have hj1 : ((j + 1 : ℕ) : ℝ) <= (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjk)
           have h2 : ((j + 1 : ℕ) : ℝ) * L₀ <= (k : ℝ) * L₀ := mul_le_mul_of_nonneg_right hj1 hLp.le; have h3 : (m.toNat : ℝ) <= (k : ℝ) * L₀ / α := (le_div_iff₀ hap).mpr (h1.trans h2); have h4 : (m.toNat : ℝ) < (N : ℝ) := lt_of_le_of_lt h3 hNgt; exact_mod_cast h4
         exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hm_ltN, hma1, hma2⟩)
       · intro m₁ hm₁ m₂ hm₂ heq; rw [mem_coe, mem_Icc] at hm₁ hm₂
         have haj_nn : 0 <= a j := le_trans (mul_nonneg (Nat.cast_nonneg j) hLp.le) (ha_lo j)
         have h1 : 0 <= m₁ := by
           have : (0 : ℝ) <= (m₁ : ℝ) := le_trans (div_nonneg haj_nn hap.le) ((Int.le_ceil lo).trans (Int.cast_le.mpr hm₁.1)); exact_mod_cast this
         have h2 : 0 <= m₂ := by
           have : (0 : ℝ) <= (m₂ : ℝ) := le_trans (div_nonneg haj_nn hap.le) ((Int.le_ceil lo).trans (Int.cast_le.mpr hm₂.1)); exact_mod_cast this
         dsimp only at heq; omega
     exact hIg.trans (by exact_mod_cast hinj)
   have hBd : Set.PairwiseDisjoint (range k : Set ℕ) B := by
     intro j₁ _ j₂ _ hne; show Disjoint (B j₁) (B j₂); rw [disjoint_left]; intro n hn1 hn2; have h1 := (mem_filter.mp hn1).2; have h2 := (mem_filter.mp hn2).2; rcases lt_or_gt_of_ne hne with hlt | hgt
     · have hle : ((j₁ + 1 : ℕ) : ℝ) <= (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
       have hL : ((j₁ + 1 : ℕ) : ℝ) * L₀ <= (j₂ : ℝ) * L₀ := mul_le_mul_of_nonneg_right hle hLp.le; linarith [ha_hi j₁, ha_lo j₂]
     · have hle : ((j₂ + 1 : ℕ) : ℝ) <= (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
       have hL : ((j₂ + 1 : ℕ) : ℝ) * L₀ <= (j₁ : ℝ) * L₀ := mul_le_mul_of_nonneg_right hle hLp.le; linarith [ha_hi j₂, ha_lo j₁]
   have hBs : (range k).biUnion B ⊆ range N := by
     intro n hn; rcases mem_biUnion.mp hn with ⟨j, _, hnj⟩; exact (mem_filter.mp hnj).1
   have hSge : (k : ℝ) * (η / α) * (1 / 2) ≤
       ∑ n ∈ range N, (g (tT (((n : ℝ) * α) • v))).re := by
     calc (k : ℝ) * (η / α) * (1 / 2)
         = ∑ _j ∈ range k, (η / α) * (1 / 2) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
       _ <= ∑ j ∈ range k, ((B j).card : ℝ) * (1 / 2) := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hBc j hj) (by norm_num)
       _ <= ∑ j ∈ range k, ∑ n ∈ B j, (g (tT (((n : ℝ) * α) • v))).re := by
             refine sum_le_sum fun j _ => ?_
             calc ((B j).card : ℝ) * (1 / 2) = ∑ _n ∈ B j, (1 / 2 : ℝ) := by
                   rw [sum_const, nsmul_eq_mul]
               _ <= ∑ n ∈ B j, (g (tT (((n : ℝ) * α) • v))).re := by
                   refine sum_le_sum fun n hn => ?_
                   have hmem := (mem_filter.mp hn).2; exact ha_good j ((n : ℝ) * α) hmem.1 (by linarith)
       _ = ∑ n ∈ (range k).biUnion B, (g (tT (((n : ℝ) * α) • v))).re := (sum_biUnion hBd).symm
       _ <= ∑ n ∈ range N, (g (tT (((n : ℝ) * α) • v))).re := sum_le_sum_of_subset_of_nonneg hBs fun n _ _ => hgNn _
   have havg1 : (k : ℝ) * (η / α) * (1 / 2) / (N : ℝ) ≤
       (1 / (N : ℝ)) * ∑ n ∈ range N, (g (tT (((n : ℝ) * α) • v))).re := by
     rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hSge hNR.le
   have havg0 : δ₀ <= (k : ℝ) * (η / α) * (1 / 2) / (N : ℝ) := by
     have hnum_nn : 0 <= (k : ℝ) * (η / α) * (1 / 2) := by positivity
     have hdiv : (k : ℝ) * (η / α) * (1 / 2) / (2 * (k : ℝ) * L₀ / α) ≤
         (k : ℝ) * (η / α) * (1 / 2) / (N : ℝ) := div_le_div_of_nonneg_left hnum_nn hNR hNle
     have heq : (k : ℝ) * (η / α) * (1 / 2) / (2 * (k : ℝ) * L₀ / α) = δ₀ := by
       dsimp only [δ₀]; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
       field_simp [hap.ne', hLp.ne', hkR]
       ring
     linarith
   exact havg0.trans havg1
 let AN : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ range N, P (tT (((n : ℝ) * α) • v)); let BN : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ range N, P (tT (((n : ℝ) * α) • v) + tT x)
 have hAl : ‖AN‖ <= ε := by
   dsimp only [AN]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
   have hsum : ‖∑ n ∈ range N, P (tT (((n : ℝ) * α) • v))‖ <= (N : ℝ) * ε := by
     calc _ <= ∑ n ∈ range N, ‖P (tT (((n : ℝ) * α) • v))‖ := norm_sum_le _ _
       _ <= ∑ _n ∈ range N, ε := by
           refine sum_le_sum fun n _ => ?_
           have hlt := hPp (tT (((n : ℝ) * α) • v)); rw [hf0 ((n : ℝ) * α), sub_zero] at hlt; exact hlt.le
       _ = (N : ℝ) * ε := by rw [sum_const, card_range, nsmul_eq_mul]
   calc (1 / (N : ℝ)) * ‖∑ n ∈ range N, P (tT (((n : ℝ) * α) • v))‖
       <= (1 / (N : ℝ)) * ((N : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum (by positivity)
     _ = ε := by field_simp [hNR.ne']
 have hBg : 2 * ε <= ‖BN‖ := by
   have hre_ge : 2 * ε <= BN.re := by
     have hsub_re : ∀ n : ℕ, (g (tT (((n : ℝ) * α) • v))).re - ε ≤
           (P (tT (((n : ℝ) * α) • v) + tT x)).re := by
       intro n; have hlt := hPp (tT (((n : ℝ) * α) • v) + tT x); have hfeq : f (tT (((n : ℝ) * α) • v) + tT x) = g (tT (((n : ℝ) * α) • v)) := by dsimp only [f, ContinuousMap.coe_mk]; rw [add_sub_cancel_right]
       rw [hfeq] at hlt
       have habs : |(P (tT (((n : ℝ) * α) • v) + tT x) - g (tT (((n : ℝ) * α) • v))).re| ≤
           ‖P (tT (((n : ℝ) * α) • v) + tT x) - g (tT (((n : ℝ) * α) • v))‖ := Complex.abs_re_le_norm _
       have hre_sub : (P (tT (((n : ℝ) * α) • v) + tT x) - g (tT (((n : ℝ) * α) • v))).re = (P (tT (((n : ℝ) * α) • v) + tT x)).re - (g (tT (((n : ℝ) * α) • v))).re := rfl; have := (abs_le.mp (habs.trans hlt.le)).1; linarith
     have hBN_re : BN.re = (1 / (N : ℝ)) * ∑ n ∈ range N, (P (tT (((n : ℝ) * α) • v) + tT x)).re := by dsimp only [BN]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
     rw [hBN_re]
     have hSre : ∑ n ∈ range N, ((g (tT (((n : ℝ) * α) • v))).re - ε) ≤
         ∑ n ∈ range N, (P (tT (((n : ℝ) * α) • v) + tT x)).re := sum_le_sum fun n _ => hsub_re n
     rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hSre; have hmul := mul_le_mul_of_nonneg_left hSre (by positivity : 0 <= 1 / (N : ℝ))
     have hsimp : (1 / (N : ℝ)) * ((∑ n ∈ range N, (g (tT (((n : ℝ) * α) • v))).re) - (N : ℝ) * ε) = (1 / (N : ℝ)) * (∑ n ∈ range N, (g (tT (((n : ℝ) * α) • v))).re) - ε := by rw [mul_sub, ← mul_assoc, one_div_mul_cancel hNR.ne', one_mul]
     dsimp only [ε] at hmul hsimp ⊢; linarith
   exact le_trans hre_ge (Complex.re_le_norm BN)
 have hApSL : ∀ (y₀ : R19), (∀ h : Z19, inL v h -> mFourier h (tT y₀) = 1) →
     ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ range N, P (tT (((n : ℝ) * α) • v) + tT y₀) - SL‖ ≤
       Cerr / (N : ℝ) := by
   intro y₀ hy₀
   have hPsm : ∑ n ∈ range N, P (tT (((n : ℝ) * α) • v) + tT y₀) = ∑ h ∈ F, c h * mFourier h (tT y₀) * ∑ n ∈ range N, (mFourier h (tT (α • v))) ^ n := by
     simp_rw [hPe]; rw [sum_comm]
     refine sum_congr rfl fun h _ => ?_
     rw [mul_sum]
     refine sum_congr rfl fun n _ => ?_
     have hfac : mFourier h (tT (((n : ℝ) * α) • v) + tT y₀) = mFourier h (tT y₀) * (mFourier h (tT (α • v))) ^ n := by rw [← tTa, mFT, mFT, mFT, dRar, dRsmr, dRsmr, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
     rw [hfac]; ring
   rw [hPsm]; rw [← sum_filter_add_sum_filter_not F (fun h => inL v h)]
   have hLp2 : ∑ h ∈ FL, c h * mFourier h (tT y₀) * ∑ n ∈ range N, (mFourier h (tT (α • v))) ^ n = (N : ℂ) * SL := by
     dsimp only [SL]; rw [mul_sum]
     refine sum_congr rfl fun h hh => ?_
     have hhL : inL v h := (mem_filter.mp hh).2; rw [hy₀ h hhL, mul_one]; have h1 : mFourier h (tT (α • v)) = 1 := by rw [mFT, dRsmr, hhL, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
     rw [h1]; simp [mul_comm]
   change ‖((1 / (N : ℝ) : ℝ) : ℂ) * ((∑ h ∈ FL, c h * mFourier h (tT y₀) * ∑ n ∈ range N, (mFourier h (tT (α • v))) ^ n) + ∑ h ∈ FnonL, c h * mFourier h (tT y₀) * ∑ n ∈ range N, (mFourier h (tT (α • v))) ^ n) - SL‖ ≤
     Cerr / (N : ℝ)
   rw [hLp2, mul_add]
   have hCn : ((1 / (N : ℝ) : ℝ) : ℂ) * ((N : ℂ) * SL) = SL := by
     have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'; push_cast
     field_simp [hNC]
   rw [hCn, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
   apply div_le_div_of_nonneg_right _ hNR.le
   calc ‖∑ h ∈ FnonL, c h * mFourier h (tT y₀) * ∑ n ∈ range N, (mFourier h (tT (α • v))) ^ n‖
       <= ∑ h ∈ FnonL, ‖c h * mFourier h (tT y₀) * ∑ n ∈ range N, (mFourier h (tT (α • v))) ^ n‖ := norm_sum_le _ _
     _ <= Cerr := by
       refine sum_le_sum fun h hh => ?_
       have hhF : h ∈ F := (mem_filter.mp hh).1; have hhnotL : ¬ inL v h := (mem_filter.mp hh).2; rw [norm_mul, norm_mul]
       have hn1 : ‖mFourier h (tT y₀)‖ = 1 := by
         rw [mFT]; have : 2 * Real.pi * Complex.I * (dR (zR h) y₀ : ℂ) = ((2 * Real.pi * dR (zR h) y₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
         rw [this, Complex.norm_exp_ofReal_mul_I]
       have hn2 : ‖mFourier h (tT (α • v))‖ = 1 := by
         rw [mFT]; have : 2 * Real.pi * Complex.I * (dR (zR h) (α • v) : ℂ) = ((2 * Real.pi * dR (zR h) (α • v) : ℝ) : ℂ) * Complex.I := by push_cast; ring
         rw [this, Complex.norm_exp_ofReal_mul_I]
       rw [hn1, mul_one]; exact mul_le_mul_of_nonneg_left (nsExp (har h hhF hhnotL) hn2 N) (norm_nonneg _)
 have hAS : ‖AN - SL‖ <= Cerr / (N : ℝ) := by
   have h0 := hApSL 0 (fun h _ => mF1 (n := 0) (by simp [dR]))
   have hto0 : tT 0 = 0 := by ext i; simp [tT]
   simpa [AN, hto0] using h0
 have hBS : ‖BN - SL‖ <= Cerr / (N : ℝ) := hApSL x (fun h hhL => by
     obtain ⟨n, hn⟩ := hL h hhL; exact mF1 hn)
 have htri : ‖BN‖ <= ‖BN - SL‖ + ‖SL - AN‖ + ‖AN‖ := by
   have h1 : BN = (BN - SL) + (SL - AN) + AN := by ring
   calc ‖BN‖ = ‖(BN - SL) + (SL - AN) + AN‖ := congrArg norm h1
     _ <= ‖(BN - SL) + (SL - AN)‖ + ‖AN‖ := norm_add_le _ _
     _ <= ‖BN - SL‖ + ‖SL - AN‖ + ‖AN‖ := by linarith [norm_add_le (BN - SL) (SL - AN)]
 rw [norm_sub_rev SL AN] at htri; linarith
lemma exPos (v x : R19)
   (hL : ∀ h : Z19, inL v h -> ∃ n : ℤ, dR (zR h) x = (n : ℝ))
   {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ t : ℝ, 0 < t ∧ ∀ i : F19, rho (t * v i - x i) < r₀ := by
 classical
 obtain ⟨t₀, ht₀⟩ := exReal v x hL (r₀ := r₀ / 2) (by linarith)
 let T₀ : ℝ := max 1 (|t₀| + 1); have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _); let K : ℕ := Nat.ceil (2 / r₀) + 1; have hK_pos : 0 < K := Nat.succ_pos _; have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
 have hK_inv : 1 / (K : ℝ) < r₀ / 2 := by
   have h1 : 2 / r₀ < (K : ℝ) := by
     have := Nat.le_ceil (2 / r₀); push_cast [K]; linarith
   have h2 : 2 < (K : ℝ) * r₀ := (div_lt_iff₀ hr₀).mp h1; rw [div_lt_div_iff₀ hKR two_pos]; linarith
 let box : Fin (K ^ 19 + 1) -> (F19 -> Fin K) := fun n i =>
   ⟨Nat.floor ((K : ℝ) * Int.fract ((n.val : ℝ) * T₀ * v i)), by
     have hfr : Int.fract ((n.val : ℝ) * T₀ * v i) < 1 := Int.fract_lt_one _; have hmul : (K : ℝ) * Int.fract ((n.val : ℝ) * T₀ * v i) < (K : ℝ) := by nlinarith
     exact Nat.floor_lt (mul_nonneg hKR.le (Int.fract_nonneg _)) |>.mpr hmul⟩
 have hClt : Fintype.card (F19 -> Fin K) < Fintype.card (Fin (K ^ 19 + 1)) := by simp
 obtain ⟨n₁, n₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hClt
 have hrec : ∀ a b : Fin (K ^ 19 + 1), a.val < b.val -> box a = box b →
     ∃ T : ℝ, T₀ <= T ∧ ∀ i : F19, rho (T * v i) < r₀ / 2 := by
   intro a b hab hba; let m : ℕ := b.val - a.val; have hm_pos : 1 <= m := by omega
   refine ⟨(m : ℝ) * T₀, ?_, ?_⟩
   · have hm1 : (1 : ℝ) <= (m : ℝ) := by exact_mod_cast hm_pos
     exact le_mul_of_one_le_left hT₀_pos.le hm1
   · intro i
     have hbi : (box a i).val = (box b i).val := congrArg (fun f => (f i).val) hba; dsimp only [box] at hbi; set fa : ℝ := Int.fract ((a.val : ℝ) * T₀ * v i); set fb : ℝ := Int.fract ((b.val : ℝ) * T₀ * v i)
     have hfa_nn : 0 <= (K : ℝ) * fa := mul_nonneg hKR.le (Int.fract_nonneg _); have hfb_nn : 0 <= (K : ℝ) * fb := mul_nonneg hKR.le (Int.fract_nonneg _); have ha_lo : (Nat.floor ((K : ℝ) * fa) : ℝ) <= (K : ℝ) * fa := Nat.floor_le hfa_nn; have ha_hi : (K : ℝ) * fa < (Nat.floor ((K : ℝ) * fa) : ℝ) + 1 := Nat.lt_floor_add_one _
     have hb_lo : (Nat.floor ((K : ℝ) * fb) : ℝ) <= (K : ℝ) * fb := Nat.floor_le hfb_nn; have hb_hi : (K : ℝ) * fb < (Nat.floor ((K : ℝ) * fb) : ℝ) + 1 := Nat.lt_floor_add_one _; rw [hbi] at ha_lo ha_hi
     have hdiff : |fb - fa| < 1 / (K : ℝ) := by
       rw [abs_lt]; have h1 : -1 < (K : ℝ) * (fb - fa) := by linarith
       have h2 : (K : ℝ) * (fb - fa) < 1 := by linarith
       constructor
       · rw [← neg_div]; exact (div_lt_iff₀' hKR).mpr (by linarith)
       · exact (lt_div_iff₀' hKR).mpr (by linarith)
     have hshift : ((m : ℝ) * T₀) * v i = (fb - fa) + ((⌊(b.val : ℝ) * T₀ * v i⌋ - ⌊(a.val : ℝ) * T₀ * v i⌋ : ℤ) : ℝ) := by
       have hmR : (m : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by dsimp only [m]; exact Nat.cast_sub (le_of_lt hab)
       rw [hmR]; dsimp only [fb, fa]; simp only [Int.fract, Int.cast_sub]; ring
     rw [hshift, rAddI]; exact lt_of_le_of_lt (rLe0 _) (hdiff.trans hK_inv)
 obtain ⟨T, hT_ge, hT_rho⟩ : ∃ T : ℝ, T₀ <= T ∧ ∀ i : F19, rho (T * v i) < r₀ / 2 := by
   rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
   · exact hrec n₁ n₂ hlt hbox
   · exact hrec n₂ n₁ hgt hbox.symm
 refine ⟨t₀ + T, ?_, ?_⟩
 · have h1 : |t₀| + 1 <= T := le_trans (le_max_right _ _) hT_ge
   linarith [neg_abs_le t₀]
 · intro i
   have hadd : (t₀ + T) * v i - x i = (t₀ * v i - x i) + T * v i := by ring
   rw [hadd]
   calc rho ((t₀ * v i - x i) + T * v i)
       <= rho (t₀ * v i - x i) + rho (T * v i) := rAddL _ _
     _ < r₀ / 2 + r₀ / 2 := add_lt_add (ht₀ i) (hT_rho i)
     _ = r₀ := by ring
def sM : Fin 10 -> ℚ
 | ⟨0, _⟩ => 1 / 2
 | ⟨1, _⟩ => 1 / 4
 | ⟨2, _⟩ => 1 / 6
 | ⟨3, _⟩ => 1 / 8
 | ⟨4, _⟩ => 1 / 10
 | ⟨5, _⟩ => 1 / 12
 | ⟨6, _⟩ => 1 / 14
 | ⟨7, _⟩ => 1 / 16
 | ⟨8, _⟩ => 1 / 18
 | ⟨9, _⟩ => 511 / 10000
def sE (m : Fin 10) : ℚ := sM m - 1 / 20
def g43 (n : ℕ) : ℚ := ∑ t ∈ range n, (4 / 3 : ℚ) ^ t
def wB (m : Fin 10) : ℚ := g43 (18 - m.val) / (4 * (sE m) ^ 2)
lemma sEp (m : Fin 10) : (0 : ℚ) < sE m := by fin_cases m <;> norm_num [sE, sM]
lemma wB9 (k : Fin 9) : wB ⟨k.val, by omega⟩ + (1 / 4 : ℚ) * ∑ l : Fin 10 with l.val < k.val, wB l < 681 ^ 2 := by
 fin_cases k <;>
   simp only [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.reduceAdd, add_zero] <;> norm_num [wB, g43, sE, sM, sum_range_succ]
lemma wB10 (k : Fin 10) : wB k + (1 / 4 : ℚ) * ∑ l : Fin 10 with l.val < k.val, wB l < 2792 ^ 2 := by
 fin_cases k <;>
   simp only [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.reduceAdd, add_zero] <;> norm_num [wB, g43, sE, sM, sum_range_succ]
lemma exTM (m : Fin 10) (a : Fin (m.val + 1) -> ℝ)
   (ha : ∀ j, 0 < a j) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < (sM m : ℝ)) : ∃ t : ℝ, ∀ j : Fin (m.val + 1), δ < rho (t * a j) := by
 by_cases hm9 : m.val = 9
 · have ha10 : ∀ j : Fin 10, 0 < a ⟨j.val, by omega⟩ := fun j => ha _
   obtain ⟨t, ht⟩ := exT2 (fun j : Fin 10 => a ⟨j.val, by omega⟩) ha10
   have hsm : sM m = 511 / 10000 := by
     have : m = ⟨9, by omega⟩ := Fin.ext hm9
     rw [this]; rfl
   rw [hsm] at hδ
   refine ⟨t, fun j => ?_⟩
   have hj := ht ⟨j.val, by omega⟩
   have hcast : ((511 / 10000 : ℚ) : ℝ) = (511 : ℝ) / 10000 := by norm_num
   rw [hcast] at hδ; exact lt_trans hδ hj
 · have hsm : (sM m : ℝ) = 1 / (2 * ((m.val + 1 : ℕ) : ℝ)) := by
     fin_cases m <;> simp_all [sM] <;> norm_num
   rw [hsm] at hδ; exact exT1 (Nat.succ_pos m.val) a ha hδ0 hδ
lemma Flg.liZQ {v : R19} {r : ℕ} (F : Flg v r)
   (K : ℕ) (hKr : K <= r) : LinearIndependent ℚ (fun k : Fin K => zQ (F.h ⟨k.val, lt_of_lt_of_le k.isLt hKr⟩)) := by
 rw [Fintype.linearIndependent_iff]; intro c hc
 suffices ∀ (d : ℕ) (k : Fin K), K - 1 - k.val = d -> c k = 0 from fun k => this _ k rfl
 intro d
 induction d using Nat.strong_induction_on with
 | ind d ih =>
   intro k hk; let fk : Fin r := ⟨k.val, lt_of_lt_of_le k.isLt hKr⟩; have hdot := congrArg (fun x => dQ x (F.w fk)) hc; rw [dQsuml] at hdot; have h0 : dQ 0 (F.w fk) = 0 := by simp [dQ]
   rw [h0] at hdot; rw [sum_eq_single k] at hdot
   · rw [dQsml, F.dQhws fk] at hdot
     have hpos : nsQ (F.w fk) ≠ 0 := ((nsQp _).mpr (F.wne fk)).ne'; exact (mul_eq_zero.mp hdot).resolve_right hpos
   · intro j _ hjk; rw [dQsml]
     rcases lt_or_gt_of_ne (fun h => hjk (Fin.ext h)) with hlt | hgt
     · have hlt_r : (⟨j.val, lt_of_lt_of_le j.isLt hKr⟩ : Fin r) < fk := hlt
       rw [F.dQhwlt hlt_r, mul_zero]
     · have hdj : K - 1 - j.val < d := by omega
       rw [ih _ hdj j rfl, zero_mul]
   · intro hmem; exact (hmem (mem_univ k)).elim
lemma rkGe {v : R19} {r : ℕ} (F : Flg v r)
   (K H : ℕ) (hKr : K <= r)
   (hH : ∀ (k : Fin K) (i : F19), (F.h ⟨k.val, lt_of_lt_of_le k.isLt hKr⟩ i).natAbs <= H) : K <= Module.finrank ℚ (Submodule.span ℚ
     ((fun h : Z19 => fun i => (h i : ℚ)) ''
       {h : Z19 | (∀ i, (h i).natAbs <= H) ∧ (∑ i, (h i : ℝ) * v i) = 0})) := by
 let S : Submodule ℚ (Q19) := Submodule.span ℚ
   ((fun h : Z19 => fun i => (h i : ℚ)) ''
     {h : Z19 | (∀ i, (h i).natAbs <= H) ∧ (∑ i, (h i : ℝ) * v i) = 0})
 let g : Fin K -> S := fun k =>
   ⟨zQ (F.h ⟨k.val, lt_of_lt_of_le k.isLt hKr⟩), by
     apply Submodule.subset_span; exact ⟨F.h ⟨k.val, lt_of_lt_of_le k.isLt hKr⟩, ⟨hH k, F.hL ⟨k.val, lt_of_lt_of_le k.isLt hKr⟩⟩, rfl⟩⟩
 have hli : LinearIndependent ℚ g := by
   have hli0 := F.liZQ K hKr; exact LinearIndependent.of_comp S.subtype hli0
 have hcard := hli.fintype_card_le_finrank; simpa using hcard
lemma main_proof : ∀ v : R19, (∀ i, v i ≠ 0) →
   let ρ : ℝ -> ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
   let rank : ℕ -> ℕ := fun H =>
     Module.finrank ℚ (Submodule.span ℚ
       ((fun h : Z19 => fun i => (h i : ℚ)) ''
         {h : Z19 | (∀ i, (h i).natAbs <= H) ∧ (∑ i, (h i : ℝ) * v i) = 0}))
   (∀ t : ℝ, 0 < t -> ∃ i, ρ (t * v i) <= 1 / 20) →
     9 <= rank 680 ∧ 10 <= rank 2791 := by
 intro v hv ρ rank hbad; have hv_ne : v ≠ 0 := fun h0 => hv 0 (congrFun h0 0); obtain ⟨r, F, hr18, hcomp⟩ := exCFlg hv_ne
 have hTg : ∀ m : Fin 10, ((sE m : ℝ)) ^ 2 ≤
       (1 / 4 : ℝ) * ∑ j : Fin r with m.val <= j.val, 1 / (nsQ (F.w j) : ℝ) := by
   intro m
   by_contra hlt
   push Not at hlt; let Sval : ℝ := (1 / 4 : ℝ) * ∑ j : Fin r with m.val <= j.val, 1 / (nsQ (F.w j) : ℝ)
   have hSn : 0 <= Sval := mul_nonneg (by norm_num) (sum_nonneg fun j _ => by
     have : (0 : ℝ) < (nsQ (F.w j) : ℝ) := by exact_mod_cast (nsQp _).mpr (F.wne j)
     positivity)
   let B : ℝ := Real.sqrt Sval; have hB_nn : 0 <= B := Real.sqrt_nonneg Sval; have hB_sq : B ^ 2 = Sval := Real.sq_sqrt hSn; have hEp : (0 : ℝ) < (sE m : ℝ) := by exact_mod_cast sEp m
   have hB_lt : B < (sE m : ℝ) := by
     have : B ^ 2 < ((sE m : ℝ)) ^ 2 := by rw [hB_sq]; exact hlt
     nlinarith
   have hmu_eq : (sM m : ℝ) = (sE m : ℝ) + 1 / 20 := by dsimp only [sE]; push_cast; ring
   let δ : ℝ := (1 / 20 + B + (sM m : ℝ)) / 2; have hδ_gt : 1 / 20 + B < δ := by dsimp only [δ]; linarith
   have hδ_lt : δ < (sM m : ℝ) := by dsimp only [δ]; linarith
   have hδ_pos : 0 < δ := by linarith
   let wpref : Fin m.val -> R19 := fun j =>
     if h : j.val < r then qR (F.w ⟨j.val, h⟩) else 0
   have hwO : ∀ j : Fin m.val, dR (wpref j) v = 0 := by
     intro j; dsimp only [wpref]
     split_ifs with h
     · exact F.dRwv ⟨j.val, h⟩
     · simp [dR]
   obtain ⟨u, a, hu_orth, ha_pos, hu_abs⟩ := exFew wpref v hv hwO; obtain ⟨t₀, ht₀⟩ := exTM m a ha_pos hδ_pos hδ_lt; let y : R19 := t₀ • u
   have hy_orth : ∀ j : Fin r, j.val < m.val -> dR (qR (F.w j)) y = 0 := by
     intro j hjm; dsimp only [y]; rw [dRsmr]; have h1 := hu_orth ⟨j.val, hjm⟩; dsimp only [wpref] at h1; simp only [j.isLt, ↓reduceDIte] at h1; rw [h1, mul_zero]
   have hy_rho : ∀ i : F19, δ < rho (y i) := by
     intro i; obtain ⟨l, hl⟩ := hu_abs i; dsimp only [y]; simp only [Pi.smul_apply, smul_eq_mul]; rw [← rMulA, hl]; exact ht₀ l
   obtain ⟨z, hz_int, hz_norm⟩ := F.oRnd hcomp m.val y hy_orth
   have hz_coord : ∀ i : F19, |z i| <= B := by
     intro i; have hsq : |z i| ^ 2 <= B ^ 2 := by rw [sq_abs, hB_sq]; exact (sqnsR z i).trans hz_norm
     nlinarith [abs_nonneg (z i)]
   let η : ℝ := (δ - B - 1 / 20) / 2; have hη_pos : 0 < η := by dsimp only [η]; linarith
   obtain ⟨t, ht_pos, ht_approx⟩ := exPos v (y + z) hz_int hη_pos; obtain ⟨i, hi_bad⟩ := hbad t ht_pos
   have hgood_i : 1 / 20 < rho (t * v i) := by
     have h1 : δ - B < rho ((y + z) i) := by
       have hsub := rSubAbs (y i) (z i); have := hy_rho i; have := hz_coord i; change δ - B < rho (y i + z i); linarith
     have h2 := rSubA ((y + z) i) (t * v i); have h3 : rho ((y + z) i - t * v i) = rho (t * v i - (y + z) i) := by rw [← rNeg]; congr 1; ring
     rw [h3] at h2; have h4 := ht_approx i; dsimp only [η] at h4; linarith
   exact not_lt_of_ge hi_bad hgood_i
 have hr10 : 10 <= r := by
   by_contra hlt
   have hle9 : r <= 9 := by omega
   have h9 := hTg ⟨9, by omega⟩
   have hempty : univ.filter (fun j : Fin r => 9 <= j.val) = ∅ := by
     ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; have := j.isLt; omega
   rw [hempty, sum_empty, mul_zero] at h9
   have hpos : (0 : ℝ) < ((sE ⟨9, by omega⟩ : ℝ)) ^ 2 := by
     have : (0 : ℝ) < (sE ⟨9, by omega⟩ : ℝ) := by exact_mod_cast sEp ⟨9, by omega⟩
     positivity
   linarith
 have hw_le : ∀ m : Fin 10, nsQ (F.w ⟨m.val, lt_of_lt_of_le m.isLt hr10⟩) <= wB m := by
   intro m; let fm : Fin r := ⟨m.val, lt_of_lt_of_le m.isLt hr10⟩; have hwm_pos : (0 : ℚ) < nsQ (F.w fm) := (nsQp _).mpr (F.wne fm); have hwm_posR : (0 : ℝ) < (nsQ (F.w fm) : ℝ) := by exact_mod_cast hwm_pos
   have hSle : ∑ j : Fin r with m.val <= j.val, 1 / (nsQ (F.w j) : ℝ) ≤
       (g43 (18 - m.val) : ℝ) / (nsQ (F.w fm) : ℝ) := by
     have hterm : ∀ j ∈ univ.filter (fun j : Fin r => m.val <= j.val), 1 / (nsQ (F.w j) : ℝ) ≤
           ((4 / 3 : ℝ) ^ (j.val - m.val)) / (nsQ (F.w fm) : ℝ) := by
       intro j hj; rw [mem_filter] at hj; have hlov := F.lvL (k := fm) (j := j) hj.2
       have hlovR : (3 / 4 : ℝ) ^ (j.val - m.val) * (nsQ (F.w fm) : ℝ) <= (nsQ (F.w j) : ℝ) := by
         have hcast : (((3 / 4 : ℚ) ^ (j.val - fm.val) * nsQ (F.w fm) : ℚ) : ℝ) <= (nsQ (F.w j) : ℝ) := Rat.cast_le.mpr hlov; simpa [fm] using hcast
       have hwj_posR : (0 : ℝ) < (nsQ (F.w j) : ℝ) := by exact_mod_cast (nsQp _).mpr (F.wne j)
       rw [div_le_div_iff₀ hwj_posR hwm_posR, one_mul]; have hinv : (4 / 3 : ℝ) ^ (j.val - m.val) * (3 / 4 : ℝ) ^ (j.val - m.val) = 1 := by rw [← mul_pow]; norm_num
       have hmul := mul_le_mul_of_nonneg_left hlovR (by positivity : (0 : ℝ) <= (4 / 3 : ℝ) ^ (j.val - m.val))
       calc (nsQ (F.w fm) : ℝ)
           = ((4 / 3 : ℝ) ^ (j.val - m.val) * (3 / 4 : ℝ) ^ (j.val - m.val)) * (nsQ (F.w fm) : ℝ) := by rw [hinv, one_mul]
         _ = (4 / 3 : ℝ) ^ (j.val - m.val) * ((3 / 4 : ℝ) ^ (j.val - m.val) * (nsQ (F.w fm) : ℝ)) := by ring
         _ <= (4 / 3 : ℝ) ^ (j.val - m.val) * (nsQ (F.w j) : ℝ) := hmul
     calc ∑ j ∈ univ.filter (fun j : Fin r => m.val <= j.val), 1 / (nsQ (F.w j) : ℝ)
         <= ∑ j ∈ univ.filter (fun j : Fin r => m.val <= j.val), ((4 / 3 : ℝ) ^ (j.val - m.val)) / (nsQ (F.w fm) : ℝ) := sum_le_sum hterm
       _ = (∑ j ∈ univ.filter (fun j : Fin r => m.val <= j.val), (4 / 3 : ℝ) ^ (j.val - m.val)) / (nsQ (F.w fm) : ℝ) := (sum_div _ _ _).symm
       _ <= (g43 (18 - m.val) : ℝ) / (nsQ (F.w fm) : ℝ) := by
         apply div_le_div_of_nonneg_right _ hwm_posR.le
         have hsub : (univ.filter (fun j : Fin r => m.val <= j.val)).image (fun j : Fin r => j.val - m.val) ⊆ range (18 - m.val) := by
           intro t ht; rcases mem_image.mp ht with ⟨j, hj, rfl⟩; rw [mem_filter] at hj; rw [mem_range]; have := j.isLt; omega
         have hinj : Set.InjOn (fun j : Fin r => j.val - m.val)
             ↑(univ.filter (fun j : Fin r => m.val <= j.val)) := by
           intro a ha b hb hab; rw [mem_coe, mem_filter] at ha hb; dsimp only at hab; exact Fin.ext (by omega)
         have hSim : ∑ j ∈ univ.filter (fun j : Fin r => m.val <= j.val), (4 / 3 : ℝ) ^ (j.val - m.val) = ∑ t ∈ (univ.filter (fun j : Fin r => m.val <= j.val)).image (fun j : Fin r => j.val - m.val), (4 / 3 : ℝ) ^ t := (sum_image (f := fun t => (4 / 3 : ℝ) ^ t) hinj).symm; rw [hSim]; have hcast : (g43 (18 - m.val) : ℝ) = ∑ t ∈ range (18 - m.val), (4 / 3 : ℝ) ^ t := by simp [g43]
         rw [hcast]; exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
   have hcomb := (hTg m).trans (mul_le_mul_of_nonneg_left hSle (by norm_num))
   have hE2p : (0 : ℝ) < 4 * ((sE m : ℝ)) ^ 2 := by
     have : (0 : ℝ) < (sE m : ℝ) := by exact_mod_cast sEp m
     positivity
   have hR : (nsQ (F.w fm) : ℝ) <= (wB m : ℝ) := by
     have h1 : (nsQ (F.w fm) : ℝ) * (4 * ((sE m : ℝ)) ^ 2) <= (g43 (18 - m.val) : ℝ) := by
       have hm := mul_le_mul_of_nonneg_left hcomb hwm_posR.le; have hsimp : (nsQ (F.w fm) : ℝ) * ((1 / 4 : ℝ) * ((g43 (18 - m.val) : ℝ) / (nsQ (F.w fm) : ℝ))) = (g43 (18 - m.val) : ℝ) / 4 := by field_simp [hwm_posR.ne']
       linarith
     have h2 := (le_div_iff₀ hE2p).mpr h1; simpa [wB] using h2
   exact_mod_cast hR
 have hh_norm : ∀ k : Fin 10, nsQ (zQ (F.h ⟨k.val, lt_of_lt_of_le k.isLt hr10⟩)) ≤
       wB k + (1 / 4 : ℚ) * ∑ l : Fin 10 with l.val < k.val, wB l := by
   intro k; let fk : Fin r := ⟨k.val, lt_of_lt_of_le k.isLt hr10⟩; have h1 := F.nsQh fk; let emb : Fin 10 -> Fin r := fun l => ⟨l.val, lt_of_lt_of_le l.isLt hr10⟩
   have hflt : univ.filter (fun l : Fin r => l < fk) = (univ.filter (fun l : Fin 10 => l.val < k.val)).image emb := by
     ext l; simp only [mem_filter, mem_univ, true_and, mem_image, emb]; constructor
     · intro hl
       have hl10 : l.val < 10 := lt_trans hl k.isLt; exact ⟨⟨l.val, hl10⟩, hl, Fin.ext rfl⟩
     · rintro ⟨l', hl', rfl⟩; exact hl'
   have hSeq : ∑ l ∈ univ.filter (fun l : Fin r => l < fk), nsQ (F.w l) = ∑ l ∈ univ.filter (fun l : Fin 10 => l.val < k.val), nsQ (F.w (emb l)) := by rw [hflt, sum_image]; intro a _ b _ hab; exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
   rw [hSeq] at h1
   have hSle : ∑ l ∈ univ.filter (fun l : Fin 10 => l.val < k.val), nsQ (F.w (emb l)) ≤
       ∑ l ∈ univ.filter (fun l : Fin 10 => l.val < k.val), wB l := sum_le_sum fun l _ => hw_le l
   have hwk := hw_le k; linarith
 have hBC : ∀ (h : Z19) (H : ℕ), nsQ (zQ h) < ((H + 1 : ℕ) : ℚ) ^ 2 -> ∀ i : F19, (h i).natAbs <= H := by
   intro h H hlt i
   have hsq : ((h i).natAbs : ℚ) ^ 2 <= nsQ (zQ h) := by
     have h1 : (zQ h i) ^ 2 <= nsQ (zQ h) := by
       unfold nsQ dQ; rw [sq]; exact single_le_sum (f := fun j : F19 => zQ h j * zQ h j)
         (fun j _ => mul_self_nonneg _) (mem_univ i)
     have h2 : ((h i).natAbs : ℚ) ^ 2 = (zQ h i) ^ 2 := by simp [zQ]
     linarith
   have hsq_lt : ((h i).natAbs : ℚ) ^ 2 < ((H + 1 : ℕ) : ℚ) ^ 2 := lt_of_le_of_lt hsq hlt
   have hnat_lt : (h i).natAbs < H + 1 := by
     by_contra hge
     have hle : H + 1 <= (h i).natAbs := Nat.le_of_not_lt hge; have hleQ : ((H + 1 : ℕ) : ℚ) <= ((h i).natAbs : ℚ) := by exact_mod_cast hle
     nlinarith
   omega
 constructor
 · apply rkGe F 9 680 (by omega)
   intro k i; apply hBC _ 680; exact lt_of_le_of_lt (hh_norm ⟨k.val, by omega⟩) (by simpa using wB9 k)
 · apply rkGe F 10 2791 hr10
   intro k i; apply hBC _ 2791; exact lt_of_le_of_lt (hh_norm k) (by simpa using wB10 k)
end Aux
end
theorem Conjectures.LonelyRunner.TrueIntegerRelationsRank : (by
  classical
  exact
    ∀ v : Fin 19 → ℝ, (∀ i, v i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let rank : ℕ → ℕ := fun H =>
      Module.finrank ℚ (Submodule.span ℚ
        ((fun h : Fin 19 → ℤ => fun i => (h i : ℚ)) ''
          {h : Fin 19 → ℤ | (∀ i, (h i).natAbs ≤ H) ∧ (∑ i, (h i : ℝ) * v i) = 0}))
    (∀ t : ℝ, 0 < t → ∃ i, ρ (t * v i) ≤ 1 / 20) →
      9 ≤ rank 680 ∧ 10 ≤ rank 2791) := by
  exact Aux.main_proof

