import Mathlib

namespace FibreBound
open Finset

abbrev Row := ℕ × ℕ × ℤ × ℤ × ℤ
def s (x : Row) := x.1
def t (x : Row) := x.2.1
def f (x : Row) := x.2.2.1
def h (x : Row) := x.2.2.2.1
def j (x : Row) := x.2.2.2.2
def g (x : Row) := (s x).gcd (t x)
def det (x : Row) : ℤ := h x * t x - j x * s x
def out (x : Row) : ℕ × ℤ := (s x * t x, f x * det x)
def wt (x : Row) : ℝ := g x

structure Box (F H S : ℕ) (x : Row) : Prop where
  sl : S < s x
  su : s x ≤ 2*S
  tl : S < t x
  tu : t x ≤ 2*S
  fn : f x ≠ 0
  fu : (f x).natAbs ≤ F
  hn : h x ≠ 0
  hu : (h x).natAbs ≤ H
  jn : j x ≠ 0
  ju : (j x).natAbs ≤ H

variable {F H S D d a b c l : ℕ} {x y : Row}

theorem row_ext (hs : s x = s y) (ht : t x = t y) (hf : f x = f y)
    (hh : h x = h y) (he : det x = det y) (hp : 0 < s x) : x = y := by
  unfold det at he
  rw [← ht, ← hs, ← hh] at he
  have hj := mul_right_cancel₀ (show (s x : ℤ) ≠ 0 by omega) (show j x * (s x : ℤ) = j y * s x by linarith)
  exact Prod.ext hs (Prod.ext ht (Prod.ext hf (Prod.ext hh hj)))

theorem Box.gp (hx : Box F H S x) : 0 < g x :=
  Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt hx.sl)

theorem Box.js (hx : Box F H S x) :
    (j x * s x).natAbs ≤ 2*H*S := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul hx.ju hx.su).trans (by nlinarith)

theorem Box.de (hx : Box F H S x) : (det x).natAbs ≤ 4*H*S := by
  have ht : (h x * t x).natAbs ≤ 2*H*S := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul hx.hu hx.tu).trans (by nlinarith)
  exact (Int.natAbs_sub_le _ _).trans (by linarith [hx.js])

theorem gd : g x ∣ (det x).natAbs := by
  rw [← Int.natCast_dvd]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
    (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) _)

theorem boundM (_hF : 1 ≤ F) (hs : H ≤ S) :
    F * (4*H*S) ≤ 4*F*S^2 := by
  calc
    _ ≤ F * (4*S*S) := by gcongr
    _ = _ := by ring

def signed (B : Finset ℕ) : Finset ℤ :=
  B.image (fun n : ℕ => (n : ℤ)) ∪ B.image (fun n : ℕ => -(n : ℤ))

theorem memSigned {B : Finset ℕ} {z : ℤ} (hz : z.natAbs ∈ B) : z ∈ signed B := by
  rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs) with e | e
  · exact mem_union_left _ (mem_image.mpr ⟨_, hz, e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_, hz, e.symm⟩)

theorem cardSigned (B : Finset ℕ) : (signed B).card ≤ 2*B.card := by
  unfold signed
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (le_of_eq (two_mul _).symm))

def mult (N k : ℕ) := (Icc 1 (N/k)).image (fun n => n*k)
theorem cardMult (N k : ℕ) : (mult N k).card ≤ N/k := by
  unfold mult
  exact card_image_le.trans (by simp [Nat.card_Icc])

theorem memMult {N k z : ℕ} (hp : 0 < z) (hz : z ≤ N) (hd : k ∣ z) :
    z ∈ mult N k := by
  have hk := Nat.pos_of_dvd_of_pos hd hp
  refine mem_image.mpr ⟨z/k, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hz⟩, Nat.div_mul_cancel hd⟩
  exact (Nat.le_div_iff_mul_le hk).mpr (by simpa using Nat.le_of_dvd hp hd)

theorem sumFib {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (r : α → β) (hr : ∀ x ∈ A, r x ∈ B) :
    ∑ y ∈ B, ((A.filter (fun x => r x = y)).card : ℝ) = (A.card : ℝ) := by
  simpa using sum_fiberwise_of_maps_to (s := A) (t := B) (g := r) hr (fun _ => (1 : ℝ))

theorem cardFib {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (r : α → β) (hr : ∀ x ∈ A, r x ∈ B) (N : ℕ)
    (bound : ∀ y ∈ B, (A.filter (fun x => r x = y)).card ≤ N) :
    A.card ≤ B.card * N := by
  have hl := sum_le_card_nsmul B (fun y => (A.filter (fun x => r x = y)).card) N bound
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hr, smul_eq_mul] at hl
  exact hl

theorem spacing (hx : Box F H S x) (_hy : Box F H S y)
    (hs : s x = s y) (ht : t x = t y) (he : det x = det y) :
    s x / g x ∣ (h x - h y).natAbs := by
  have eq : (h x - h y) * (t x : ℤ) = (j x - j y) * (s x : ℤ) := by
    unfold det at he
    rw [← hs, ← ht] at he
    linear_combination he
  have hd : s x ∣ (h x - h y).natAbs * t x := by
    rw [← Int.natAbs_natCast (t x), ← Int.natAbs_mul, eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_left _ _
  apply (Nat.coprime_div_gcd_div_gcd hx.gp).dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_left hx.gp).mp
  unfold g
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

def slot (H : ℕ) (x : Row) := (h x + (H : ℤ)).toNat / (s x / g x)

theorem smallSlot (hx : Box F H S x) (hs : H ≤ S) : slot H x < 3 * g x := by
  have eq : g x * (s x / g x) = s x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : 0 < s x / g x := Nat.pos_of_mul_pos_left (eq.symm ▸ Nat.zero_lt_of_lt hx.sl)
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [mul_assoc, eq]
  have := hx.hu
  have := hx.sl
  omega

theorem sameSlot (hx : Box F H S x) (hy : Box F H S y)
    (hs : s x = s y) (ht : t x = t y) (he : det x = det y)
    (hc : slot H x = slot H y) : h x = h y := by
  let q := s x / g x
  have eq : g x * q = s x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : 0 < q := Nat.pos_of_mul_pos_left (by rw [eq]; exact Nat.zero_lt_of_lt hx.sl :
    0 < g x * q)
  have hg : g x = g y := by unfold g; rw [hs, ht]
  unfold slot at hc
  rw [← hs, ← hg] at hc
  have h1 := Nat.div_add_mod (h x + (H : ℤ)).toNat q
  have h2 := Nat.div_add_mod (h y + (H : ℤ)).toNat q
  change _ / q = _ / q at hc
  rw [hc] at h1
  have h3 := Nat.mod_lt (h x + (H : ℤ)).toNat hp
  have h4 := Nat.mod_lt (h y + (H : ℤ)).toNat hp
  have hd : q ∣ (h x - h y).natAbs := spacing hx hy hs ht he
  have hx' := hx.hu
  have hy' := hy.hu
  by_contra hn
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hd
  omega

def tag (x : Row) := (s x, f x)

theorem tagSquare (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x) (hs : H ≤ S)
    (ho : ∀ x ∈ A, ∀ y ∈ A, out x = out y)
    (ha : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y) :
    (A.card : ℝ)^2 ≤ 3 * ∑ x ∈ A, wt x := by
  have hh (x : Row) (hx : x ∈ A) (y : Row) (hy : y ∈ A) :
      s x = s y ∧ t x = t y ∧ f x = f y ∧ det x = det y ∧ g x = g y := by
    obtain ⟨hs', hf⟩ := Prod.mk.inj (ha x hx y hy)
    obtain ⟨ht, he⟩ := Prod.mk.inj (ho x hx y hy)
    rw [← hs'] at ht
    rw [← hf] at he
    have ht' := mul_left_cancel₀ (Nat.ne_of_gt (Nat.zero_lt_of_lt (hb _ hx).sl)) ht
    exact ⟨hs', ht', hf, mul_left_cancel₀ (hb _ hx).fn he, by unfold g; rw [hs', ht']⟩
  have hl (x : Row) (hx : x ∈ A) : (A.card : ℝ) ≤ 3 * wt x := by
    have hi : A.card ≤ (range (3*g x)).card := by
      apply card_le_card_of_injOn (slot H)
      · intro y hy
        apply mem_range.mpr
        rw [(hh x hx y hy).2.2.2.2]
        exact smallSlot (hb _ hy) hs
      · intro y hy z hz e
        obtain ⟨h1,h2,h3,h4,_⟩ := hh y hy z hz
        exact row_ext h1 h2 h3 (sameSlot (hb _ hy) (hb _ hz) h1 h2 h4 e)
          h4 (Nat.zero_lt_of_lt (hb _ hy).sl)
    rw [card_range] at hi
    unfold wt
    exact_mod_cast hi
  rw [mul_sum]
  simpa [sq] using sum_le_sum hl

set_option maxHeartbeats 500000 in
theorem outputSquare (hF : 1 ≤ F) (hs : H ≤ S)
    (hD : ∀ n ∈ Icc 1 (4*F*S^2), n.divisors.card ≤ D)
    (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x)
    (z w : ℕ) (hz : z ∈ Icc 1 (4*F*S^2)) (hw : 0 < w)
    (ho : ∀ x ∈ A, out x = (z,(w : ℤ))) :
    (A.card : ℝ)^2 ≤ 6 * (D : ℝ)^2 * ∑ x ∈ A, wt x := by
  obtain he | ⟨x,hx⟩ := A.eq_empty_or_nonempty
  · simp [he]
  have hw' : w ≤ 4*F*S^2 := by
    have hm := congrArg Int.natAbs (Prod.mk.inj (ho x hx)).2
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hm
    rw [← hm]
    exact (Nat.mul_le_mul (hb _ hx).fu (hb _ hx).de).trans (boundM hF hs)
  let B := z.divisors ×ˢ signed w.divisors
  have hm (y : Row) (hy : y ∈ A) : tag y ∈ B := by
    obtain ⟨e1,e2⟩ := Prod.mk.inj (ho _ hy)
    apply mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨e1 ▸ dvd_mul_right (s y) (t y), Nat.ne_of_gt (mem_Icc.mp hz).1⟩
    · apply memSigned
      have he' := congrArg Int.natAbs e2
      rw [Int.natAbs_mul, Int.natAbs_natCast] at he'
      exact Nat.mem_divisors.mpr ⟨he' ▸ dvd_mul_right _ _, hw.ne'⟩
  have hc : (B.card : ℝ) ≤ 2*(D : ℝ)^2 := by
    have h : B.card ≤ D*(2*D) := by
      unfold B; rw [card_product]
      exact Nat.mul_le_mul (hD _ hz) ((cardSigned _).trans
        (Nat.mul_le_mul_left _ (hD w (mem_Icc.mpr ⟨hw, hw'⟩))))
    convert (show (B.card : ℝ) ≤ (D : ℝ)*(2*D) by exact_mod_cast h) using 1
    ring
  let L := fun k => A.filter (fun x => tag x = k)
  have hsub (k) : L k ⊆ A := filter_subset _ _
  have hk (k) (_ : k ∈ B) : ((L k).card : ℝ)^2 ≤ 3 * ∑ x ∈ L k, wt x :=
    tagSquare _ (fun x h => hb x (hsub _ h)) hs
      (fun x h y h' => (ho x (hsub _ h)).trans (ho y (hsub _ h')).symm)
      (fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  calc
    _ = (∑ k ∈ B, ((L k).card : ℝ))^2 := by rw [sumFib A B tag hm]
    _ ≤ (B.card : ℝ) * ∑ k ∈ B, ((L k).card : ℝ)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (2*(D : ℝ)^2) * ∑ k ∈ B, 3 * ∑ x ∈ L k, wt x :=
      mul_le_mul hc (sum_le_sum hk) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      unfold L
      rw [← mul_sum, sum_fiberwise_of_maps_to hm wt]
      ring

def key (x : Row) := (f x, t x, h x, det x)

theorem keyCount (hF : 1 ≤ F) (hs : H ≤ S)
    (hD : ∀ n ∈ Icc 1 (4*F*S^2), n.divisors.card ≤ D)
    (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x)
    (hk : ∀ x ∈ A, ∀ y ∈ A, key x = key y) : A.card ≤ D := by
  obtain he | ⟨x,hx⟩ := A.eq_empty_or_nonempty
  · simp [he]
  let n := (j x * s x).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (mul_ne_zero (hb _ hx).jn
    (by exact_mod_cast (Nat.zero_lt_of_lt (hb _ hx).sl).ne'))
  have hu : n ≤ 4*F*S^2 := by
    apply (hb _ hx).js.trans
    apply le_trans _ (boundM hF hs)
    calc
      2*H*S ≤ 4*H*S := by gcongr; norm_num
      _ ≤ F*(4*H*S) := Nat.le_mul_of_pos_left _ hF
  refine le_trans ?_ (hD n (mem_Icc.mpr ⟨hn,hu⟩))
  apply card_le_card_of_injOn s
  · intro y hy
    have ek := hk x hx y hy
    simp only [key, Prod.mk.injEq] at ek
    obtain ⟨_,ht,hh,hd⟩ := ek
    unfold det at hd
    rw [ht,hh] at hd
    have ej : j x * (s x : ℤ) = j y * s y := by linarith
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hn.ne'⟩
    unfold n
    rw [ej, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_left _ _
  · intro y hy z hz hsz
    have ek := hk y hy z hz
    simp only [key, Prod.mk.injEq] at ek
    exact row_ext hsz ek.2.1 ek.1 ek.2.2.1 ek.2.2.2 (Nat.zero_lt_of_lt (hb _ hy).sl)

def groupOK (a c r : ℕ) (x : Row) : Prop :=
  a ∣ (f x).natAbs ∧ g x = r ∧ r*c ∣ (det x).natAbs

theorem groupCount (hF : 1 ≤ F) (hs : H ≤ S)
    (hD : ∀ n ∈ Icc 1 (4*F*S^2), n.divisors.card ≤ D)
    (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x)
    (hn : ∀ x ∈ A, det x ≠ 0) (r : ℕ) (hk : ∀ x ∈ A, groupOK a c r x) :
    A.card ≤ (2*(F/a) * ((2*S/r) * (2*H * (2*(4*H*S/(r*c)))))) * D := by
  let B := signed (mult F a) ×ˢ (mult (2*S) r ×ˢ
    (signed (Icc 1 H) ×ˢ signed (mult (4*H*S) (r*c))))
  have hm (x) (hx : x ∈ A) : key x ∈ B := by
    obtain ⟨hf,hg,hd⟩ := hk x hx
    have hbx := hb _ hx
    have ht : r ∣ t x := hg ▸ (show g x ∣ t x from Nat.gcd_dvd_right _ _)
    exact mem_product.mpr ⟨memSigned (memMult (Int.natAbs_pos.mpr hbx.fn) hbx.fu hf),
      mem_product.mpr ⟨memMult (Nat.zero_lt_of_lt hbx.tl) hbx.tu ht, mem_product.mpr
      ⟨memSigned (mem_Icc.mpr ⟨Int.natAbs_pos.mpr hbx.hn,hbx.hu⟩),
       memSigned (memMult (Int.natAbs_pos.mpr (hn x hx)) hbx.de hd)⟩⟩⟩
  have hk' (k) (_ : k ∈ B) : (A.filter (fun x => key x = k)).card ≤ D := by
    apply keyCount hF hs hD _ (fun x h => hb _ (mem_filter.mp h).1)
    exact fun x h y h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  refine (cardFib A B key hm D hk').trans (Nat.mul_le_mul_right _ ?_)
  unfold B
  simp only [card_product]
  exact Nat.mul_le_mul ((cardSigned _).trans (Nat.mul_le_mul_left _ (cardMult _ _)))
    (Nat.mul_le_mul (cardMult _ _) (Nat.mul_le_mul
      ((cardSigned _).trans (Nat.mul_le_mul_left _ (by simp [Nat.card_Icc])))
      ((cardSigned _).trans (Nat.mul_le_mul_left _ (cardMult _ _)))))

theorem groupArith {N : ℕ} (hd : a*b*c = d)
    (hc : N ≤ (2*(F/a) * ((2*S/(b*l)) * (2*H * (2*(4*H*S/(b*l*c)))))) * D) :
    d * (N * (b*l)) * l ≤ 64*D*F*(H*S)^2 := by
  calc
    _ ≤ d * (((2*(F/a) * ((2*S/(b*l)) * (2*H * (2*(4*H*S/(b*l*c)))))) * D) * (b*l)) * l :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))
    _ = 8*D*H * (F/a*a) * (2*S/(b*l)*(b*l)) * (4*H*S/(b*l*c)*(b*l*c)) := by
      rw [← hd]
      ring
    _ ≤ 8*D*H * F * (2*S) * (4*H*S) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
        (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)
    _ = _ := by ring

abbrev Idx := ℕ × ℕ × ℕ
def indices (d S : ℕ) := d.divisors ×ˢ (d.divisors ×ˢ Icc 1 (2*S))
def rel (d : ℕ) (x : Row) (k : Idx) :=
  ∃ c, k.1*k.2.1*c = d ∧ groupOK k.1 c (k.2.1*k.2.2) x

theorem splitIndex (hx : Box F H S x) (hd : 0 < d)
    (hv : d ∣ (f x * det x).natAbs) :
    ∃ k ∈ indices d S, rel d x k := by
  obtain ⟨r,hr⟩ := (gd (x := x))
  rw [Int.natAbs_mul, hr] at hv
  obtain ⟨a,u,ha,hu,he⟩ := Nat.dvd_mul.mp hv
  obtain ⟨b,c,hb,hc,hbc⟩ := Nat.dvd_mul.mp hu
  have hab : a*b*c = d := by rw [mul_assoc, hbc, he]
  obtain ⟨l,hl⟩ := hb
  have hlp : 0 < l := Nat.pos_of_mul_pos_left (by rw [← hl]; exact hx.gp : 0 < b*l)
  have hlu : l ≤ 2*S := (Nat.le_of_dvd hx.gp (show l ∣ g x by rw [hl]; exact dvd_mul_left _ _)).trans
    ((Nat.le_of_dvd (Nat.zero_lt_of_lt hx.sl) (Nat.gcd_dvd_left _ _)).trans hx.su)
  have ha' : a ∣ d := ⟨u,he.symm⟩
  have hb' : b ∣ d := by rw [← hab]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨(a,b,l), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha',hd.ne'⟩, mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨hb',hd.ne'⟩, mem_Icc.mpr ⟨hlp,hlu⟩⟩⟩, c,hab,ha,hl,?_⟩
  change b*l*c ∣ (det x).natAbs
  rw [hr,hl]
  exact mul_dvd_mul_left _ hc

theorem weightGroup (hF : 1 ≤ F) (hs : H ≤ S)
    (hD : ∀ n ∈ Icc 1 (4*F*S^2), n.divisors.card ≤ D)
    (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x)
    (hn : ∀ x ∈ A, det x ≠ 0) (hk : (a,b,l) ∈ indices d S)
    (hr : ∀ x ∈ A, rel d x (a,b,l)) :
    (d : ℝ) * (∑ x ∈ A, wt x) ≤ 64*D*F*((H : ℝ)*S)^2 * (1/(l : ℝ)) := by
  obtain ⟨ha,hb',hl⟩ : a ∈ d.divisors ∧ b ∈ d.divisors ∧ l ∈ Icc 1 (2*S) := by
    simpa only [indices, mem_product] using hk
  have hlp : 0 < l := (mem_Icc.mp hl).1
  rw [← div_eq_mul_one_div, le_div_iff₀ (by exact_mod_cast hlp : (0 : ℝ) < l)]
  obtain he | ⟨x,hx⟩ := A.eq_empty_or_nonempty
  · rw [he,sum_empty,mul_zero,zero_mul]
    positivity
  obtain ⟨c,hc,_⟩ := hr x hx
  have hrel (y) (hy : y ∈ A) : groupOK a c (b*l) y := by
    obtain ⟨c',hc',hg⟩ := hr y hy
    have eq : c' = c := mul_left_cancel₀ (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb')).ne' (hc'.trans hc.symm)
    exact eq ▸ hg
  have hh := groupArith (a := a) (b := b) (l := l) (c := c) hc
    (groupCount hF hs hD A hb hn _ hrel)
  have hw : ∑ x ∈ A, wt x = (A.card : ℝ) * ((b*l : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => congrArg Nat.cast (hrel y hy).2.1
  rw [hw]
  exact_mod_cast hh

theorem weighted (hF : 1 ≤ F) (hs : H ≤ S) (hd : d ∈ Icc 1 (4*F*S^2))
    (hD : ∀ n ∈ Icc 1 (4*F*S^2), n.divisors.card ≤ D)
    (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x)
    (hn : ∀ x ∈ A, det x ≠ 0) (hv : ∀ x ∈ A, d ∣ (f x * det x).natAbs) :
    (d : ℝ) * (∑ x ∈ A, wt x) ≤ 64*(D : ℝ)^3*F*((H : ℝ)*S)^2 *
      (∑ l ∈ Icc 1 (2*S), (1 : ℝ)/l) := by
  classical
  have hex (x : Row) (hx : x ∈ A) := splitIndex (hb x hx) (mem_Icc.mp hd).1 (hv x hx)
  choose! code hcode hrel using hex
  let K := 64*(D : ℝ)*F*((H : ℝ)*S)^2
  let W := ∑ l ∈ Icc 1 (2*S), (1 : ℝ)/l
  calc
    _ = ∑ k ∈ indices d S, (d : ℝ) * ∑ x ∈ A with code x = k, wt x := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hcode wt]
    _ ≤ ∑ k ∈ indices d S, K * (1/(k.2.2 : ℝ)) := by
      apply sum_le_sum
      rintro ⟨a,b,l⟩ hk
      apply weightGroup hF hs hD _ (fun x h => hb _ (mem_filter.mp h).1)
        (fun x h => hn _ (mem_filter.mp h).1) hk
      intro y hy
      rw [← (mem_filter.mp hy).2]
      exact hrel _ (mem_filter.mp hy).1
    _ = (d.divisors.card : ℝ)^2 * K * W := by
      unfold indices W
      rw [sum_product]
      simp only [sum_product, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ (D : ℝ)^2 * K * W := by
      have hcard : (d.divisors.card : ℝ) ≤ D := by exact_mod_cast hD _ hd
      have hK : 0 ≤ K := by unfold K; positivity
      have hW : 0 ≤ W := sum_nonneg fun _ _ => by positivity
      gcongr
    _ = _ := by unfold K W; ring

def target (d : ℕ) (p : ℕ × ℕ) : ℕ × ℤ := (p.1, ((d*p.2 : ℕ) : ℤ))

theorem energy (hF : 1 ≤ F) (hs : H ≤ S) (hd : d ∈ Icc 1 (4*F*S^2))
    (hD : ∀ n ∈ Icc 1 (4*F*S^2), n.divisors.card ≤ D)
    (A : Finset Row) (hb : ∀ x ∈ A, Box F H S x) :
    let P := Icc 1 (4*F*S^2)
    (d : ℝ) * (∑ z ∈ P, ∑ w ∈ P, ((A.filter (fun x => out x = target d (z,w))).card : ℝ)^2) ≤
      384 * (D : ℝ)^5 * (F : ℝ) * ((H : ℝ) * S)^2 *
        (∑ i ∈ Icc 1 (2*S), (1 : ℝ) / i) := by
  intro P
  let B := (P ×ˢ P).image (target d)
  let G := A.filter (fun x => out x ∈ B)
  let L := fun q => A.filter (fun x => out x = q)
  have hdp : 0 < d := (mem_Icc.mp hd).1
  have hinj : Function.Injective (target d) := by
    intro p q e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (mul_left_cancel₀ hdp.ne' (Int.ofNat_inj.mp e2))
  have ho (x) (hx : x ∈ G) : ∃ w ∈ P, f x * det x = ((d*w : ℕ) : ℤ) := by
    obtain ⟨⟨z,w⟩,hp,he⟩ := mem_image.mp (mem_filter.mp hx).2
    exact ⟨w,(mem_product.mp hp).2,(Prod.mk.inj he.symm).2⟩
  have hn (x) (hx : x ∈ G) : det x ≠ 0 := by
    obtain ⟨w,hw,e⟩ := ho _ hx
    have hp : 0 < d*w := Nat.mul_pos hdp (mem_Icc.mp hw).1
    intro he
    rw [he,mul_zero] at e
    omega
  have hv (x) (hx : x ∈ G) : d ∣ (f x * det x).natAbs := by
    obtain ⟨w,_,e⟩ := ho _ hx
    rw [e,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  have hwt := weighted hF hs hd hD G (fun x h => hb _ (mem_filter.mp h).1) hn hv
  have hsq (q) (hq : q ∈ B) :
      ((L q).card : ℝ)^2 ≤ 6*(D : ℝ)^2 * ∑ x ∈ L q, wt x := by
    obtain ⟨⟨z,w⟩,hp,rfl⟩ := mem_image.mp hq
    exact outputSquare hF hs hD _ (fun x h => hb _ (mem_filter.mp h).1) z (d*w)
      (mem_product.mp hp).1 (Nat.mul_pos hdp (mem_Icc.mp (mem_product.mp hp).2).1)
      (fun x h => (mem_filter.mp h).2)
  calc
    _ = (d : ℝ) * ∑ q ∈ B, ((L q).card : ℝ)^2 := by
      unfold B
      rw [sum_image hinj.injOn, sum_product]
    _ ≤ (d : ℝ) * ∑ q ∈ B, 6*(D : ℝ)^2 * ∑ x ∈ L q, wt x :=
      mul_le_mul_of_nonneg_left (sum_le_sum hsq) (by positivity)
    _ = 6*(D : ℝ)^2 * ((d : ℝ) * ∑ x ∈ G, wt x) := by
      unfold L G
      rw [← mul_sum, sum_fiberwise_eq_sum_filter, mul_left_comm]
    _ ≤ 6*(D : ℝ)^2 * (64*(D : ℝ)^3*F*((H : ℝ)*S)^2 *
        (∑ i ∈ Icc 1 (2*S), (1 : ℝ)/i)) :=
      mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = _ := by ring

end FibreBound

open FibreBound Finset

set_option maxHeartbeats 600000 in


theorem Conjectures.Goldbach.FixedEvenDilatedDeterminantFibreEnergy : (by
  classical
  exact ∀ (F H S d D : ℕ), 1 ≤ F → 1 ≤ H → H ≤ S →
    let M := 4*F*S^2
    let P := Finset.Icc 1 M
    d ∈ P → (∀ n ∈ P, n.divisors.card ≤ D) →
    let I := Finset.Ioc S (2*S)
    let J := fun a : ℕ => (Finset.Icc (-(a : ℤ)) (a : ℤ)).erase 0
    let X := I ×ˢ (I ×ˢ (J F ×ˢ (J H ×ˢ J H)))
    let C := fun z w : ℕ => ((X.filter (fun u =>
      u.1 * u.2.1 = z ∧
      u.2.2.1 * (u.2.2.2.1 * (u.2.1 : ℤ) - u.2.2.2.2 * (u.1 : ℤ)) =
        ((d*w : ℕ) : ℤ))).card : ℝ)
    (d : ℝ) * (∑ z ∈ P, ∑ w ∈ P, (C z w)^2) ≤
      384 * (D : ℝ)^5 * (F : ℝ) * ((H : ℝ) * S)^2 *
        (∑ j ∈ Finset.Icc 1 (2*S), (1 : ℝ) / j)) := by
  intro F H S d D hF hH hs M P hd hD I J X C
  have hj (n : ℕ) (z : ℤ) (hz : z ∈ J n) : z ≠ 0 ∧ z.natAbs ≤ n := by
    obtain ⟨hn,hu⟩ := mem_erase.mp hz
    obtain ⟨hl,hr⟩ := mem_Icc.mp hu
    exact ⟨hn,by omega⟩
  have hb (x : Row) (hx : x ∈ X) : Box F H S x := by
    simp only [X, mem_product, I, mem_Ioc] at hx
    obtain ⟨⟨sl,su⟩,⟨tl,tu⟩,hf,hh,hj'⟩ := hx
    exact ⟨sl,su,tl,tu,(hj _ _ hf).1,(hj _ _ hf).2,(hj _ _ hh).1,(hj _ _ hh).2,
      (hj _ _ hj').1,(hj _ _ hj').2⟩
  have hc (z w : ℕ) :
      C z w = ((X.filter (fun x => out x = target d (z,w))).card : ℝ) := by
    simp only [C, out, target, Prod.mk.injEq, s, t, f, det, h, j]
  simp_rw [hc]
  exact energy hF hs hd hD X hb
