import Mathlib

open Finset
namespace Shell442
noncomputable section

def cnt (A B : Finset ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if f a b = n then (1 : ℝ) else 0

lemma mass {A B S : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ B, f x y ∈ S) (g : ℕ → ℝ) :
    ∑ n ∈ S, cnt A B f n * g n = ∑ x ∈ A, ∑ y ∈ B, g (f x y) := by
  simp only [cnt, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  simp [ite_mul, h x hx y hy]

lemma total {A B S : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ B, f x y ∈ S) :
    ∑ n ∈ S, cnt A B f n = (A.card : ℝ) * B.card := by
  simpa [mul_comm] using mass h (fun _ => 1)

def dif (d x y : ℕ) := x + d - y

lemma energy {A B S : Finset ℕ} {d : ℕ}
    (hs : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ S)
    (ha : ∀ x ∈ A, ∀ y ∈ A, y < x + d)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y < x + d) :
    ∑ n ∈ S, (cnt A B (· + ·) n)^2 =
      ∑ n ∈ range (2*d), cnt A A (dif d) n * cnt B B (dif d) n := by
  have hd : ∀ x ∈ A, ∀ y ∈ A, dif d x y ∈ range (2*d) := by
    intro x hx y hy
    have := ha y hy x hx
    have hpos := ha x hx x hx
    simp only [dif, mem_range]
    omega
  simp only [pow_two]
  rw [mass hs, mass hd]
  unfold cnt
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w hw => sum_congr rfl fun y hy => ?_
  have hah := ha x hx z hz
  have hbh := hb w hw y hy
  simp only [dif]
  have u := Nat.sub_add_cancel hah.le
  have v := Nat.sub_add_cancel hbh.le
  have ee : z+w = x+y ↔ w+d-y = x+d-z := by
    constructor <;> intro he <;> linarith only [u, v, he]
  exact if_congr ee rfl rfl

lemma center {S : Finset ℕ} (h : (S.card : ℝ) ≠ 0)
    {f g : ℕ → ℝ} {a b : ℝ} (hf : S.sum f = a) (hg : S.sum g = b) :
    (∑ n ∈ S, (f n - a / S.card) * (g n - b / S.card)) =
      (∑ n ∈ S, f n * g n) - a*b/S.card := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, hf, hg]
  field_simp
  <;> ring

lemma centerSq {S : Finset ℕ} (h : (S.card : ℝ) ≠ 0)
    {f : ℕ → ℝ} {a : ℝ} (hf : S.sum f = a) :
    (∑ n ∈ S, (f n - a / S.card)^2) = (∑ n ∈ S, (f n)^2) - a*a/S.card := by
  simp only [pow_two, center h hf hf]

lemma selfbound {A : Finset ℕ} {d : ℕ} {C : ℝ}
    (hd : 0 < d) (ha : ∀ x ∈ A, ∀ y ∈ A, y < x + d)
    (hu : ∀ x ∈ A, x < 2*d)
    (hc : ∀ n < 4*d, cnt A A (· + ·) n ≤ C) :
    (∑ n ∈ range (2*d), (cnt A A (dif d) n - (A.card : ℝ)*A.card / ((2*d : ℕ) : ℝ))^2) ≤
      (C - (A.card : ℝ)^2 / ((2*d : ℕ) : ℝ)) * (A.card : ℝ)^2 := by
  have hs : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ range (4*d) := by
    intro x hx y hy
    have := hu x hx
    have := hu y hy
    rw [mem_range]
    omega
  have hh : ∀ x ∈ A, ∀ y ∈ A, dif d x y ∈ range (2*d) := by
    intro x hx y hy
    have := ha y hy x hx
    have hpos := ha x hx x hx
    simp only [dif, mem_range]
    omega
  have hz : ((range (2*d)).card : ℝ) ≠ 0 := by rw [card_range]; positivity
  have e := centerSq hz (total hh)
  simp only [card_range, pow_two] at e
  have eq := energy hs ha ha
  simp only [pow_two] at eq
  rw [← eq] at e
  simp only [pow_two]
  rw [e]
  have ub : (∑ n ∈ range (4*d), cnt A A (· + ·) n * cnt A A (· + ·) n) ≤
      C * ((A.card : ℝ) * A.card) := by
    rw [← total hs, mul_sum]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hc n (mem_range.mp hn))
      (by unfold cnt; positivity)
  simp only [div_eq_mul_inv]
  linarith only [ub]

lemma cross {A B S : Finset ℕ} {d : ℕ} {C : ℝ}
    (hd : 0 < d) (sz : S.card = 2*d)
    (hs : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S)
    (ha : ∀ x ∈ A, ∀ y ∈ A, y < x+d)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y < x+d)
    (ua : ∀ x ∈ A, x < 2*d) (ub : ∀ x ∈ B, x < 2*d)
    (ca : ∀ n < 4*d, cnt A A (· + ·) n ≤ C)
    (cb : ∀ n < 4*d, cnt B B (· + ·) n ≤ C) :
    (∑ n ∈ S, (cnt A B (· + ·) n - (A.card : ℝ)*B.card / S.card)^2)^2 ≤
      ((C - (A.card : ℝ)^2 / S.card) * (A.card : ℝ)^2) *
      ((C - (B.card : ℝ)^2 / S.card) * (B.card : ℝ)^2) := by
  have hD {X : Finset ℕ} (h : ∀ x ∈ X, ∀ y ∈ X, y < x+d) :
      ∀ x ∈ X, ∀ y ∈ X, dif d x y ∈ range (2*d) := by
    intro x hx y hy
    have := h y hy x hx
    simp only [dif, mem_range]
    omega
  have hz : (S.card : ℝ) ≠ 0 := by rw [sz]; positivity
  have hz' : ((range (2*d)).card : ℝ) ≠ 0 := by rw [card_range]; positivity
  have e := center hz' (total (hD ha)) (total (hD hb))
  rw [card_range, ← energy hs ha hb] at e
  rw [centerSq hz (total hs), sz,
    show (A.card : ℝ) * B.card * (A.card * B.card) = A.card * (A.card : ℝ) * (B.card * (B.card : ℝ)) by ring,
    ← e]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have a := selfbound hd ha ua ca
  have b := selfbound hd hb ub cb
  exact mul_le_mul a b (by positivity) (le_trans (by positivity) a)

lemma fluct {I H S : Finset ℕ} (hi : I ⊆ S) (hh : H ⊆ I)
    (hz : (I.card : ℝ) ≠ 0) (f : ℕ → ℝ) (m : ℝ) :
    let p := (H.card : ℝ) / I.card
    |(∑ n ∈ H, 2 * f n) - p * (∑ n ∈ I, 2 * f n)| ^ 4 ≤
      16 * (∑ n ∈ S, (f n - m)^2)^2 * ((I.card : ℝ) * p * (1 - p))^2 := by
  intro p
  let w := fun n => if n ∈ H then (1 : ℝ) else 0
  have ew (g : ℕ → ℝ) : ∑ n ∈ I, w n * g n = ∑ n ∈ H, g n := by
    simp [w, ite_mul, sum_ite_mem, inter_eq_right.mpr hh]
  have tw : I.sum w = H.card := by simpa using ew (fun _ => 1)
  have var : ∑ n ∈ I, (w n - p)^2 = I.card * p * (1 - p) := by
    unfold p
    rw [centerSq hz tw]
    have ee : ∑ n ∈ I, (w n)^2 = H.card := by rw [← tw]; exact sum_congr rfl fun n _ => by simp [w, ite_pow]
    rw [ee]
    field_simp
    <;> ring
  have pe : p * I.card = H.card := div_mul_cancel₀ _ hz
  have cov : (∑ n ∈ H, 2 * f n) - p * (∑ n ∈ I, 2 * f n) =
      2 * ∑ n ∈ I, (w n - p) * (f n - m) := by
    simp only [sub_mul, sum_sub_distrib, ew, ← mul_sum, sum_const, nsmul_eq_mul]
    linear_combination -2 * m * pe
  have cs := sum_mul_sq_le_sq_mul_sq I (fun n => w n - p) (fun n => f n - m)
  have su : ∑ n ∈ I, (f n - m)^2 ≤ ∑ n ∈ S, (f n - m)^2 :=
    sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => sq_nonneg _
  have hc := cs.trans (mul_le_mul_of_nonneg_left su (by positivity))
  rw [var] at hc
  rw [cov, (by decide : Even 4).pow_abs] 
  calc
    _ = 16 * ((∑ n ∈ I, (w n - p) * (f n - m)) ^2)^2 := by ring
    _ ≤ 16 * ((I.card * p * (1 - p)) * ∑ n ∈ S, (f n - m)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hc 2) (by norm_num)
    _ = _ := by ring

end
end Shell442
open Shell442

set_option maxHeartbeats 4000000 in

theorem Conjectures.Goldbach.OrigB54DyadicUpperShellHolder442HoleReopening : (letI := Classical.propDecidable;
∀ (k C : ℕ) (A : Finset ℕ),
  1 ≤ k →
  let L : ℕ := 2 ^ (k + 1)
  let Alt : Finset ℕ := A.filter (fun a => a < 2 ^ k)
  let Aprev : Finset ℕ := A.filter (fun a => 2 ^ (k - 1) ≤ a ∧ a < 2 ^ k)
  let Acur : Finset ℕ := A.filter (fun a => 2 ^ k ≤ a ∧ a < 2 ^ (k + 1))
  let Iup : Finset ℕ := Finset.Ico (3 * 2 ^ (k - 1)) (2 ^ (k + 1))
  let rA : ℕ → ℕ := fun n => A.sum (fun a => (A.filter (fun b => a + b = n)).card)
  let wk : ℕ → ℕ := fun n => Aprev.sum (fun a => (Aprev.filter (fun b => a + b = n)).card)
  let Mp : ℕ → ℕ := fun n => 2 * Alt.sum (fun a => (Acur.filter (fun b => a + b = n)).card)
  let Hup : Finset ℕ := Iup.filter (fun n => wk n = 0)
  (∀ n ∈ Iup, rA n = wk n + Mp n) ∧
  (2 * (2 ^ (k - 1) - Hup.card) ≤ Aprev.card ^ 2 + Aprev.card) ∧
  ((∀ m < 2 ^ (k + 2), rA m ≤ C) →
    let hp : ℝ := (Hup.card : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ)
    let Sp : ℝ := Iup.sum (fun n => (Mp n : ℝ))
    let Sh : ℝ := Hup.sum (fun n => (Mp n : ℝ))
    |Sh - hp * Sp| ^ 4 ≤
      16 * ((C : ℝ) - (Alt.card : ℝ) ^ 2 / (L : ℝ)) * (Alt.card : ℝ) ^ 2 *
        ((C : ℝ) - (Acur.card : ℝ) ^ 2 / (L : ℝ)) * (Acur.card : ℝ) ^ 2 *
        ((((2 ^ (k - 1) : ℕ) : ℝ) * hp * (1 - hp)) ^ 2))) := by
  classical
  intro k C A hk L B D E I r w M H
  let t := 2^(k-1)
  let d := 2^k
  have dt : d = 2*t := by unfold d t; conv_lhs => rw [show k = k-1+1 by omega, pow_succ, mul_comm]
  have ld : L = 2*d := by unfold L d; rw [pow_succ, mul_comm]
  have cd : 2^(k+2) = 4*d := by unfold d; rw [pow_add]; ring
  have hd : 0 < d := by unfold d; positivity
  have ci : I.card = t := by
    rw [Nat.card_Ico]
    change L - 3*t = t
    omega
  have hi (n) (hn : n ∈ I) : 3*t ≤ n ∧ n < L := mem_Ico.mp hn
  have b (x) (hx : x ∈ B) : x ∈ A ∧ x < d := by simpa only [B, mem_filter] using hx
  have e (x) (hx : x ∈ E) : x ∈ A ∧ d ≤ x ∧ x < L := by simpa only [E, mem_filter] using hx
  have rr (n) : (r n : ℝ) = cnt A A (· + ·) n := by
    simp only [r, cnt, Nat.cast_sum, ← sum_boole]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> simp_all only
  have mm (n) : (M n : ℝ) = 2 * cnt B E (· + ·) n := by
    simp only [M, cnt, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ← sum_boole]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> simp_all only
  have hh : H ⊆ I := by intro n hn; simp only [H, mem_filter] at hn; exact hn.1
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have bounds := hi n hn
    letI decShell := Classical.propDecidable
    let g (x y : ℕ) := if x+y = n then 1 else 0
    have sw : (∑ x ∈ B, ∑ y ∈ E, g x y) = ∑ x ∈ E, ∑ y ∈ B, g x y := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [g, add_comm x y]
    have aux (P Q : Finset ℕ) :
        (∑ x ∈ P, (Q.filter (fun y => x+y=n)).card) = ∑ x ∈ P, ∑ y ∈ Q, g x y := by
      simp [g, sum_boole]
    unfold r w M
    rw [aux, aux, aux, two_mul, ← add_assoc]
    conv_rhs => rhs; rw [sw]
    simp only [D, B, E, sum_filter, ← sum_add_distrib, ite_sum_zero]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    change (if x + y = n then 1 else 0) =
      (if t ≤ x ∧ x < d then (if t ≤ y ∧ y < d then (if x+y=n then 1 else 0) else 0) else 0) +
      (if x < d then (if d ≤ y ∧ y < L then (if x+y=n then 1 else 0) else 0) else 0) +
      (if d ≤ x ∧ x < L then (if y < d then (if x+y=n then 1 else 0) else 0) else 0)
    split_ifs <;> first | rfl | (clear aux sw g decShell; omega)
  · let f : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), Nat.add_comm⟩
    have sub : I \ H ⊆ D.sym2.image f := by
      intro n hn
      obtain ⟨hn, h⟩ := mem_sdiff.mp hn
      have hw : w n ≠ 0 := by simpa [H, hn] using h
      by_contra nh
      apply hw
      refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro y hy
      simp only [mem_filter] at hy
      exact nh (mem_image.mpr ⟨s(x,y), mk_mem_sym2_iff.mpr ⟨hx, hy.1⟩, hy.2⟩)
    have bound := (card_le_card sub).trans card_image_le
    rw [card_sdiff_of_subset hh, ci, card_sym2,
      Nat.choose_two_right] at bound
    rw [Nat.add_sub_cancel, add_mul, one_mul, ← pow_two] at bound
    omega
  · intro hc p sp sh
    let S := Ico d (3*d)
    have sz : S.card = 2*d := by simp only [S, Nat.card_Ico]; omega
    have sub : I ⊆ S := by
      intro n hn
      have := hi n hn
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have sa (X : Finset ℕ) (hx : X ⊆ A) (n) (hn : n < 4*d) :
        cnt X X (· + ·) n ≤ (C : ℝ) := by
      have h := hc n (by omega)
      apply le_trans _ (show (r n : ℝ) ≤ C by exact_mod_cast h)
      rw [rr]
      unfold cnt
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hx (by intros; positivity))
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hx (by intros; positivity)
    have cb := sa B (fun x hx => (b x hx).1)
    have ce := sa E (fun x hx => (e x hx).1)
    have cr := cross (S := S) (A := B) (B := E) hd sz
      (fun x hx y hy => by have := b x hx; have := e y hy; rw [mem_Ico]; omega)
      (fun x _ y hy => by have := b y hy; omega)
      (fun x hx y hy => by have := e x hx; have := e y hy; omega)
      (fun x hx => by have := b x hx; omega) (fun x hx => by have := e x hx; omega) cb ce
    have nz : (I.card : ℝ) ≠ 0 := by rw [ci]; unfold t; positivity
    have fl := fluct sub hh nz (cnt B E (· + ·))
      ((B.card : ℝ) * E.card / S.card)
    dsimp only at fl
    rw [ci] at fl
    rw [show S.card = L by omega] at cr fl
    unfold sh sp p
    simp only [mm]
    apply fl.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cr (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg _)).trans
    change _ ≤ 16 * ((C : ℝ) - (B.card : ℝ)^2 / L) * (B.card : ℝ)^2 *
      ((C : ℝ) - (E.card : ℝ)^2 / L) * (E.card : ℝ)^2 * ((t : ℝ) * (H.card / (t : ℝ)) * (1 - H.card / (t : ℝ)))^2
    exact le_of_eq (by ring)
