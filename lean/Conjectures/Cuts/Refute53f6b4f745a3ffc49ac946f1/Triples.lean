import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Sampling
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes

/-!
Inspect three successive tied radii. Write p, D and q for their
gaps in the sequence of maximizing indices. Normalize the middle
pair to occupy frequencies 0 and D. Transport along each progression
uses powers of the ratios of adjacent radii. Reversal interchanges
the two outside gaps.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem spectral.unit_mul {v : ℤ → ℂ} (hv : spectral v c₀) {x : ℂ} (hx : ‖x‖ = 1) :
    spectral (fun i => x*v i) c₀ := by
  simpa only [div_inv_eq_mul,mul_comm] using hv.unit_div (show ‖x⁻¹‖ = 1 by simp [hx])

def row3 {α : Type} (a b c : α) (k : ℕ) : α :=
  if k = 0 then a else if k = 1 then b else c

theorem row3_cases (k : ℕ) (hk : k < 3) : k=0 ∨ k=1 ∨ k=2 := by omega

theorem term_move (a : ℕ → ℂ) {r s : ℝ} (_hr : 0 < r) (hs : 0 < s) (i : ℤ) :
    term a r i = ((r/s:ℝ):ℂ)^i * term a s i := by
  rw [term,term,Complex.ofReal_div,div_zpow,div_eq_mul_inv]
  have he : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

theorem seq_move (a : ℕ → ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n l : ℕ) (i : ℤ) :
    normSeq a r n l i = ((r/s:ℝ):ℂ)^((n:ℤ)+i-l) * normSeq a s n l i := by
  have hu : ((r/s:ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos hr hs).ne'
  rw [normSeq,normSeq,term_move a hr hs,term_move a hr hs,zpow_sub₀ hu,mul_div_mul_comm]

structure Trio where
  p : ℤ
  D : ℤ
  q : ℤ
  a : ℝ
  b : ℝ
  v : ℕ → ℤ → ℂ
  hp : 0 < p
  hD : 0 < D
  hq : 0 < q
  ha : 0 < a
  hb : 0 < b
  la : a < 1
  lb : b < 1
  spec : ∀ k < 3, spectral (v k) c₀
  bound : ∀ k < 3, ∀ i, ‖v k i‖ ≤ 1
  first : ∀ i, v 0 i = (a:ℂ)^i * v 1 i
  last : ∀ i, v 1 i = (b:ℂ)^(i-D) * v 2 i
  base : v 1 0 = 1
  next : ‖v 1 D‖ = 1
  before : ‖v 0 (-p)‖ = 1
  after : ‖v 2 (D+q)‖ = 1

namespace Profile
variable (P : Profile)

def trio (j : ℕ) : Trio :=
  let n := P.idx (j+1)
  let l := P.idx (j+2)
  let x := P.rad j
  let y := P.rad (j+1)
  let z := P.rad (j+2)
  let u := normSeq P.a y n n (P.gap (j+1))
  have hx : 0 < x := P.rad_pos j
  have hy : 0 < y := P.rad_pos (j+1)
  have hz : 0 < z := P.rad_pos (j+2)
  have hl : (n:ℤ) + P.gap (j+1) = l := by
    dsimp only [l,n]
    exact_mod_cast (P.idx_succ (j+1)).symm
  have hu : ‖u‖ = 1 :=
    P.norm_seq_at hy (P.left (j+1)) (P.right (j+1)) hl
  { p := P.gap j
    D := P.gap (j+1)
    q := P.gap (j+2)
    a := x/y
    b := y/z
    v := row3 (normSeq P.a x n n) (normSeq P.a y n n)
      (fun i => u*normSeq P.a z n l i)
    hp := by exact_mod_cast P.gap_pos j
    hD := by exact_mod_cast P.gap_pos (j+1)
    hq := by exact_mod_cast P.gap_pos (j+2)
    ha := div_pos hx hy
    hb := div_pos hy hz
    la := (div_lt_one hy).mpr (P.rad_mono (by omega : j < j+1))
    lb := (div_lt_one hz).mpr (P.rad_mono (by omega : j+1 < j+2))
    spec := by
      intro k hk
      rcases row3_cases k hk with rfl|rfl|rfl
      · exact P.spectral_seq (n := n) (P.rad_late j) (P.right j)
      · exact P.spectral_seq (n := n) (P.rad_late (j+1)) (P.left (j+1))
      exact (P.spectral_seq (n := n) (P.rad_late (j+2)) (P.left (j+2))).unit_mul hu
    bound := by
      intro k hk i
      rcases row3_cases k hk with rfl|rfl|rfl
      · exact P.norm_seq (n := n) hx (P.right j) i
      · exact P.norm_seq (n := n) hy (P.left (j+1)) i
      change ‖u*normSeq P.a z n l i‖ ≤ 1
      rw [norm_mul,hu,one_mul]
      exact P.norm_seq hz (P.left (j+2)) i
    first := by
      intro i
      have h := seq_move P.a hx hy n n i
      rw [show (n:ℤ)+i-n = i by omega] at h
      exact h
    last := by
      intro i
      change normSeq P.a y n n i =
        ((y/z:ℝ):ℂ)^(i-P.gap (j+1):ℤ) * (u * normSeq P.a z n l i)
      have h := seq_move P.a hy hz n l i
      rw [show (n:ℤ)+i-l = i-P.gap (j+1) by omega] at h
      rw [mul_left_comm,← h]
      have he : term P.a y l ≠ 0 := P.term_pos hy (P.right (j+1))
      unfold u normSeq
      rw [hl]
      field_simp
    base := by
      change normSeq P.a y n n 0 = 1
      rw [normSeq,add_zero,div_self (P.term_pos hy (P.left (j+1)))]
    next := hu
    before := by
      apply P.norm_seq_at (n := n) hx (P.right j) (P.left j)
      dsimp only [n]
      have := P.idx_succ j
      omega
    after := by
      change ‖u * normSeq P.a z n l (P.gap (j+1) + P.gap (j+2):ℤ)‖ = 1
      rw [norm_mul,hu,one_mul]
      apply P.norm_seq_at hz (P.left (j+2)) (P.right (j+2))
      have hs : (l:ℤ) + P.gap (j+2) = P.idx (j+2+1) := by
        exact_mod_cast (P.idx_succ (j+2)).symm
      omega }

end Profile

namespace Trio
variable (T : Trio)

theorem base_left : T.v 0 0 = 1 := by rw [T.first,zpow_zero,T.base,one_mul]

theorem next_right : T.v 2 T.D = T.v 1 T.D := by
  simpa only [sub_self,zpow_zero,one_mul] using (T.last T.D).symm

theorem left_abs : ‖T.v 1 (-T.p)‖ = T.a^T.p := by
  have h := T.before
  rw [T.first,norm_mul,norm_zpow,Complex.norm_real,Real.norm_of_nonneg T.ha.le,
    zpow_neg,inv_mul_eq_one₀ (zpow_pos T.ha _).ne'] at h
  exact h.symm

theorem right_abs : ‖T.v 1 (T.D+T.q)‖ = T.b^T.q := by
  rw [T.last,add_sub_cancel_left,norm_mul,T.after,mul_one,norm_zpow,Complex.norm_real,
    Real.norm_of_nonneg T.hb.le]

theorem power : (T.a^T.p)^2 + (T.b^T.q)^2 ≤ c₀^2-2 := by
  have h := (T.spec 1 (by decide)).four (neg_neg_of_pos T.hp) T.hD
    (show T.D < T.D+T.q by linarith [T.hq])
  rw [T.left_abs,T.base,T.next,T.right_abs,norm_one] at h
  linarith only [h]

end Trio
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem unit_rpow {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {i : ℤ} (hi : 0 ≤ i) :
    ‖(a:ℂ)^i‖ ≤ 1 := by
  rw [norm_zpow,Complex.norm_real,Real.norm_of_nonneg ha.le]
  exact zpow_le_one₀ ha ha' hi

theorem equation_rev {a : ℝ} (ha : 0 < a) {x y : ℂ} {i : ℤ}
    (he : x = (a:ℂ)^i * y) : y = (a:ℂ)^(-i)*x := by
  rw [he,zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero _ (by exact_mod_cast ha.ne'))]

namespace Trio
variable (T : Trio)

def flip : Trio where
  p := T.q
  q := T.p
  D := T.D
  a := T.b
  b := T.a
  v k i := T.v (2-k) (T.D-i) / T.v 1 T.D
  hp := T.hq
  hq := T.hp
  hD := T.hD
  ha := T.hb
  hb := T.ha
  la := T.lb
  lb := T.la
  spec := by
    intro k hk
    simpa only [sub_eq_add_neg] using
      (((T.spec (2-k) (by omega)).translate T.D).flip).unit_div T.next
  bound := by
    intro k hk i
    rw [norm_div,T.next,div_one]
    exact T.bound _ (by omega) _
  first := by
    intro i
    change T.v 2 (T.D-i) / _ = _ * (T.v 1 (T.D-i) / _)
    have he := equation_rev T.hb (T.last (T.D-i))
    rw [show -(T.D-i-T.D) = i by omega] at he
    rw [he,mul_div_assoc]
  last := by
    intro i
    change T.v 1 (T.D-i) / _ = _ * (T.v 0 (T.D-i) / _)
    have he := equation_rev T.ha (T.first (T.D-i))
    rw [neg_sub] at he
    rw [he,mul_div_assoc]
  base := by simp only [sub_zero]; exact div_self (unit_ne T.next)
  next := by norm_num [T.base,T.next]
  before := by norm_num [T.after,T.next,T.next_right]
  after := by norm_num [T.before,T.next]

def turn := (T.v 1 T.D)⁻¹
def leftTurn := (T.v 0 (-T.p))⁻¹
def rightTurn := (T.v 2 (T.D+T.q))⁻¹

theorem turn_unit : ‖T.turn‖ = 1 := by rw [turn,norm_inv,T.next,inv_one]
theorem left_unit : ‖T.leftTurn‖ = 1 := by rw [leftTurn,norm_inv,T.before,inv_one]
theorem right_unit : ‖T.rightTurn‖ = 1 := by rw [rightTurn,norm_inv,T.after,inv_one]

def lx (r : ℤ) (k : ℕ) : ℂ := row3 1 ((T.a:ℂ)^(r-T.p))
  ((T.a:ℂ)^(r-T.p)*(T.b:ℂ)^(r-T.p)) k * T.leftTurn

def rx (s : ℤ) (k : ℕ) : ℂ := row3 ((T.a:ℂ)^(s-T.q)*(T.b:ℂ)^(s-T.q))
  ((T.b:ℂ)^(s-T.q)) 1 k * T.rightTurn

def f (k : ℕ) := slice (T.v k) T.D 0 1 T.turn
def g (r : ℤ) (k : ℕ) := slice (T.v k) T.D (-T.p) (T.lx r k) T.turn
def h (s : ℤ) (k : ℕ) := slice (T.v k) T.D (T.D+T.q) (T.rx s k) T.turn

theorem lx_le {r : ℤ} (hr : T.p ≤ r) (k : ℕ) : ‖T.lx r k‖ ≤ 1 := by
  rw [lx,norm_mul,T.left_unit,mul_one,row3]
  have ha := unit_rpow T.ha T.la.le (sub_nonneg.mpr hr)
  have hb := unit_rpow T.hb T.lb.le (sub_nonneg.mpr hr)
  split
  · exact norm_one.le
  split
  · exact ha
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

theorem rx_le {s : ℤ} (hs : T.q ≤ s) (k : ℕ) : ‖T.rx s k‖ ≤ 1 := by
  rw [rx,norm_mul,T.right_unit,mul_one,row3]
  have ha := unit_rpow T.ha T.la.le (sub_nonneg.mpr hs)
  have hb := unit_rpow T.hb T.lb.le (sub_nonneg.mpr hs)
  split
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  split
  · exact hb
  exact norm_one.le

theorem size_slice {k : ℕ} (hk : k < 3) (b : ℤ) (x : ℂ) (hx : ‖x‖ ≤ 1) (n : ℤ) :
    ‖slice (T.v k) T.D b x T.turn n‖ ≤ 1 := by
  rw [slice,norm_mul,norm_mul,norm_zpow,T.turn_unit,one_zpow,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (T.bound k hk _)

theorem f_bdd {k : ℕ} (hk : k < 3) (n : ℤ) : ‖T.f k n‖ ≤ 1 :=
  T.size_slice hk 0 1 norm_one.le n
theorem g_bdd {r : ℤ} (hr : T.p ≤ r) {k : ℕ} (hk : k < 3) (n : ℤ) :
    ‖T.g r k n‖ ≤ 1 := T.size_slice hk _ _ (T.lx_le hr k) n
theorem h_bdd {s : ℤ} (hs : T.q ≤ s) {k : ℕ} (hk : k < 3) (n : ℤ) :
    ‖T.h s k n‖ ≤ 1 := T.size_slice hk _ _ (T.rx_le hs k) n

theorem f_zero : T.f 0 0 = 1 := by simp [f,slice,T.base_left]
theorem f_one : T.f 2 1 = 1 := by
  simp [f,slice,T.next_right,turn,unit_ne T.next]
theorem g_zero (r : ℤ) : T.g r 0 0 = 1 := by
  simp [g,slice,lx,row3,leftTurn,unit_ne T.before]
theorem h_zero (s : ℤ) : T.h s 2 0 = 1 := by
  simp [h,slice,rx,row3,rightTurn,unit_ne T.after]

theorem f_anchor (hq : T.q = T.D) : ‖T.f 2 2‖ = 1 := by
  have he := T.after
  rw [hq] at he
  simpa [f,slice,norm_mul,norm_zpow,T.turn_unit,mul_two] using he

theorem g_anchor (j : ℤ) (hj : -T.p+T.D*j=T.D+T.q) : ‖T.g T.p 2 j‖ = 1 := by
  simp [g,slice,lx,row3,hj,T.left_unit,norm_zpow,T.turn_unit,T.after]

end Trio
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

abbrev Track := ℕ → ℤ → ℂ

structure Flow (a b : ℝ) (D d : ℤ) (X : Track) : Prop where
  first : ∀ n, X 0 n = (a:ℂ)^(D*n+d) * X 1 n
  last : ∀ n, X 1 n = (b:ℂ)^(D*n+d-D) * X 2 n
  bound : ∀ k < 3, ∀ n, ‖X k n‖ ≤ 1

theorem Flow.scaled {a b : ℝ} {D d : ℤ} {X : Track} (h : Flow a b D d X)
    (m h₀ r : ℤ) (hD : D=m*h₀) (hd : d=m*r) : Flow (a^m) (b^m) h₀ r X := by
  refine ⟨fun n => ?_,fun n => ?_,h.bound⟩
  · rw [Complex.ofReal_zpow,← zpow_mul,h.first,hD,hd,show m*(h₀*n+r)=m*h₀*n+m*r by ring]
  rw [Complex.ofReal_zpow,← zpow_mul,h.last,hD,hd,
    show m*(h₀*n+r-h₀)=m*h₀*n+m*r-m*h₀ by ring]

namespace Trio
variable (T : Trio)

theorem f_flow : Flow T.a T.b T.D 0 T.f := by
  refine ⟨fun n => ?_,fun n => ?_,fun _ hk n => T.f_bdd hk n⟩
  · simp only [f,slice,zero_add,add_zero,T.first]
    ring
  simp only [f,slice,zero_add,add_zero,T.last]
  ring

theorem g_flow {r : ℤ} (hr : T.p ≤ r) : Flow T.a T.b T.D (-r) (T.g r) := by
  refine ⟨fun n => ?_,fun n => ?_,fun _ hk n => T.g_bdd hr hk n⟩
  · have he : (T.a:ℂ)^(-T.p+T.D*n) = (T.a:ℂ)^(T.D*n + -r) * (T.a:ℂ)^(r-T.p) := by
      rw [← zpow_add₀ (by exact_mod_cast T.ha.ne' : (T.a:ℂ) ≠ 0)]
      congr 1
      ring
    simp only [g,lx,row3,slice,↓reduceIte,one_ne_zero,T.first,he]
    ring
  have he : (T.b:ℂ)^(-T.p+T.D*n-T.D) =
      (T.b:ℂ)^(T.D*n + -r-T.D) * (T.b:ℂ)^(r-T.p) := by
    rw [← zpow_add₀ (by exact_mod_cast T.hb.ne' : (T.b:ℂ) ≠ 0)]
    congr 1
    ring
  norm_num [g,lx,row3,slice,T.last,he]
  ring

theorem h_flow {s : ℤ} (hs : T.q ≤ s) : Flow T.a T.b T.D (T.D+s) (T.h s) := by
  refine ⟨fun n => ?_,fun n => ?_,fun _ hk n => T.h_bdd hs hk n⟩
  · have he : (T.a:ℂ)^(T.D*n+(T.D+s)) =
        (T.a:ℂ)^(T.D+T.q+T.D*n) * (T.a:ℂ)^(s-T.q) := by
      rw [← zpow_add₀ (by exact_mod_cast T.ha.ne' : (T.a:ℂ) ≠ 0)]
      congr 1
      ring
    norm_num [h,rx,row3,slice,T.first,he]
    ring
  have he : (T.b:ℂ)^(T.D*n+(T.D+s)-T.D) =
      (T.b:ℂ)^(T.D+T.q+T.D*n-T.D) * (T.b:ℂ)^(s-T.q) := by
    rw [← zpow_add₀ (by exact_mod_cast T.hb.ne' : (T.b:ℂ) ≠ 0)]
    congr 1
    ring
  norm_num [h,rx,row3,slice,T.last,he]
  ring

theorem f_abs (k : ℕ) (n : ℤ) : ‖T.f k n‖ = ‖T.v k (T.D*n)‖ := by
  simp [f,slice,norm_zpow,T.turn_unit]

theorem h_abs (s : ℤ) (hs : T.q ≤ s) (k : ℕ) (n : ℤ) :
    ‖T.h s k n‖ ≤ ‖T.v k (T.D+T.q+T.D*n)‖ := by
  rw [h,slice,norm_mul,norm_mul,norm_zpow,T.turn_unit,one_zpow,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (T.rx_le hs k)

theorem ordinary {r : ℤ} (hr : T.p ≤ r) (hp : ¬ T.D ∣ T.p)
    {k : ℕ} (hk : k < 3) :
    Fits 0 c₀ (T.f k) (T.g r k) (fun _ => 0) :=
  (T.spec k hk).double cap_pos.le T.hD (by simpa using hp : ¬ T.D ∣ -T.p)
    T.turn_unit norm_one.le (T.lx_le hr k)

theorem sharp {r : ℤ} (hr : T.p ≤ r) (hp : ¬ T.D ∣ T.p)
    (h₂ : ¬ T.D ∣ T.p*2) {η : ℝ} (hη : η = 4/5 ∨ η = 1) (h₃ : η = 1 → ¬ T.D ∣ T.p*3)
    {k : ℕ} (hk : k < 3) :
    Fits η c₀ (T.f k) (T.g r k) (fun _ => 0) :=
  (T.spec k hk).fine cap_pos.le T.hD (by simpa using hp : ¬ T.D ∣ -T.p)
    (by simpa [neg_mul] using h₂) hη (fun h => by simpa [neg_mul] using h₃ h)
    T.turn_unit norm_one.le (T.lx_le hr k)

theorem distinct {r s : ℤ} (hr : T.p ≤ r) (hs : T.q ≤ s) (hp : ¬ T.D ∣ T.p)
    (hq : ¬ T.D ∣ T.q) (hn : ¬ T.D ∣ T.p+T.q) {k : ℕ} (hk : k < 3) :
    Fits 0 c₀ (T.f k) (T.g r k) (T.h s k) := by
  have hc : ¬ T.D ∣ T.D+T.q := fun h => hq ((dvd_add_right (dvd_refl _)).mp h)
  have hbc : ¬ T.D ∣ -T.p-(T.D+T.q) := by
    intro hd
    have he := dvd_neg.mpr hd
    rw [show -(-T.p-(T.D+T.q))=T.D+(T.p+T.q) by ring] at he
    exact hn ((dvd_add_right (dvd_refl _)).mp he)
  exact (T.spec k hk).triple cap_pos.le T.hD (by simpa using hp : ¬ T.D ∣ -T.p) hc hbc
    T.turn_unit norm_one.le (T.lx_le hr k) (T.rx_le hs k)

end Trio
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Packed Box

def two (a b : ℝ) : Box.Vector := fun i => if i = 0 then a else b

def four (a b t g : ℝ) : Box.Vector :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then t else g

theorem two_unit {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    UnitVec (two a b) 2 := by
  intro i _
  unfold two
  split
  · exact ⟨ha,ha'⟩
  · exact ⟨hb,hb'⟩

theorem four_unit {a b t g : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    UnitVec (four a b t g) 4 := by
  intro i _
  unfold four
  split_ifs
  · exact ⟨ha,ha'⟩
  · exact ⟨hb,hb'⟩
  · exact ⟨ht,ht'⟩
  · exact ⟨hg,hg'⟩

theorem two_value (a b : ℝ) (i j : ℕ) :
    value (degrees i j) (two a b) 2 = a^i*b^j := by
  norm_num [value,degrees,two,prod_range_succ]

theorem four_value (a b t g : ℝ) (i j l m : ℕ) :
    value (multi i j l m) (four a b t g) 4 = a^i*b^j*t^l*g^m := by
  norm_num [value,multi,four,prod_range_succ]

def Factors (d : ℕ) (z : Box.Vector) (E : ℕ → ℤ → Point) (X : Track) (u : ℤ → ℂ) :=
  ∀ n : ℤ, ‖u n‖ ≤ 1 ∧ ∀ k < 3, X k n = value (E k n) z d * u n

theorem match_model {A : Grid} {U : Taper} {B : Domain} {d j₀ : ℕ} {n₀ : ℤ}
    {E : ℕ → ℕ → ℤ → Point} (hr : (model A U d E j₀ n₀).RuledOut B)
    {z : Box.Vector} (hz : UnitVec z d) (hb : B.Allows z) {ν : ℂ} (hν : ‖ν‖ = 1)
    (F : ℕ → Track) (u : ℕ → ℤ → ℂ)
    (h : ∀ k < 3, Fits (A.h/5) c₀ (F 0 k) (F 1 k) (F 2 k))
    (hv : ∀ j < A.d, Factors d z (fun k => E k j) (F j) (u j))
    (h0 : u 0 0 = 1) (h1 : u 0 1 = 1) (h2 : u 1 0 = 1)
    (h3 : u j₀ n₀ = if j₀ = 2 then 1 else ν) : False := by
  let w c := u (c / A.m) (A.freq (c % A.m))
  have hdiv (c : ℕ) (hc : c < A.cols) : c / A.m < A.d :=
    (Nat.div_lt_iff_lt_mul (by unfold Grid.m; omega)).mpr
      (by simpa only [mul_comm A.d] using (show c < A.m*A.d from hc))
  apply hr hz hb hν (F := fun k j => F j k) (u := w)
  · intro k hk
    refine ⟨h k hk,fun c hc => ?_⟩
    exact (hv _ (hdiv c hc) _).2 k hk
  intro c hc
  refine ⟨(hv _ (hdiv c hc) _).1,?_⟩
  change linePin j₀ n₀ _ _ ≠ 0 → u _ _ = axisPhase ν (linePin j₀ n₀ _ _)
  generalize c / A.m = j
  generalize A.freq (c % A.m) = n
  rw [linePin]
  split
  · rename_i hp
    intro _
    rw [axisPhase,ite_eq_left rfl]
    rcases hp with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · exact h0
    · exact h1
    · exact h2
  split
  · rename_i hp
    rw [hp.1,hp.2,h3]
    split <;> norm_num [axisPhase]
  simp

theorem match_pair {A : Grid} {U : Taper} {B : Domain} {d j₀ : ℕ} {n₀ : ℤ}
    {E : ℕ → ℕ → ℤ → Point} (hr : (model A U d E j₀ n₀).RuledOut B)
    (hd : A.d = 2) (hj : j₀ < 2)
    {z : Box.Vector} (hz : UnitVec z d) (hb : B.Allows z)
    {X Y : Track} {u v : ℤ → ℂ}
    (h : ∀ k < 3, Fits (A.h/5) c₀ (X k) (Y k) (fun _ => 0))
    (hx : Factors d z (fun k => E k 0) X u)
    (hy : Factors d z (fun k => E k 1) Y v)
    (h0 : u 0 = 1) (h1 : u 1 = 1) (h2 : v 0 = 1)
    (h3 : ‖row3 u v v j₀ n₀‖ = 1) : False := by
  refine match_model hr hz hb h3 (row3 X Y (fun _ _ => 0)) (row3 u v v) h ?_ h0 h1 h2 ?_
  · intro j hj'
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · exact hx
    exact hy
  rw [ite_eq_right (by omega)]

theorem match_triple {A : Grid} {U : Taper} {B : Domain} {d : ℕ}
    {E : ℕ → ℕ → ℤ → Point} (hr : (model A U d E 2 0).RuledOut B)
    (hd : A.d = 3) {z : Box.Vector} (hz : UnitVec z d) (hb : B.Allows z)
    {X Y Z : Track} {u v w : ℤ → ℂ}
    (h : ∀ k < 3, Fits (A.h/5) c₀ (X k) (Y k) (Z k))
    (hx : Factors d z (fun k => E k 0) X u)
    (hy : Factors d z (fun k => E k 1) Y v)
    (hw : Factors d z (fun k => E k 2) Z w)
    (h0 : u 0 = 1) (h1 : u 1 = 1) (h2 : v 0 = 1) (h3 : w 0 = 1) : False := by
  refine match_model hr hz hb (ν := 1) norm_one (row3 X Y Z) (row3 u v w) h ?_ h0 h1 h2 ?_
  · intro j hj
    rcases row3_cases j (by omega) with rfl|rfl|rfl
    · exact hx
    · exact hy
    exact hw
  exact h3

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box

def Movement (a b : ℝ) (h d : ℤ) (X : Track) :=
  ∀ n : ℤ,
    (0 ≤ h*n+d → X 0 n = (a:ℂ)^(h*n+d).toNat * X 1 n) ∧
    (h*n+d ≤ 0 → X 1 n = (a:ℂ)^(-(h*n+d)).toNat * X 0 n) ∧
    (h ≤ h*n+d → X 1 n = (b:ℂ)^(h*n+d-h).toNat * X 2 n) ∧
    (h*n+d ≤ h → X 2 n = (b:ℂ)^(h-(h*n+d)).toNat * X 1 n) ∧
    ∀ k < 3, ‖X k n‖ ≤ 1

theorem Flow.moves {a b : ℝ} {h d : ℤ} {X : Track} (H : Flow a b h d X)
    (ha : 0 < a) (hb : 0 < b) : Movement a b h d X := by
  intro n
  refine ⟨fun ht => ?_,fun ht => ?_,fun ht => ?_,fun ht => ?_,fun k hk => H.bound k hk n⟩
  · rw [← zpow_natCast,Int.toNat_of_nonneg ht,H.first]
  · rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
    exact equation_rev ha (H.first n)
  · rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),H.last]
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),← neg_sub]
  exact equation_rev hb (H.last n)

def pivot (h d : ℤ) (X : Track) (n : ℤ) :=
  X (if h*n+d ≤ 0 then 0 else if h ≤ h*n+d then 2 else 1) n

theorem Movement.factors {a b : ℝ} {h : ℕ} {d : ℤ} {X : Track}
    (H : Movement a b h d X) :
    Factors 2 (two a b) (fun k n => rows h k ((h:ℤ)*n+d)) X (pivot h d X) := by
  intro n
  obtain ⟨h1,h2,h3,h4,h5⟩ := H n
  set w := (h:ℤ)*n+d
  have hp : pivot h d X n =
      X (if w ≤ 0 then 0 else if h ≤ w then 2 else 1) n := rfl
  refine ⟨by rw [hp]; apply h5; split_ifs <;> decide,?_⟩
  intro k hk
  change X k n = (value (rows h k w) (two a b) 2:ℂ) * pivot h d X n
  rw [hp,rows,two_value,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  by_cases hw : w ≤ 0
  · have hw' : w ≤ h := by omega
    have h0 : w.toNat=0 := by omega
    have h0' : (w-h).toNat=0 := by omega
    rw [ite_eq_left hw]
    rcases row3_cases k hk with rfl|rfl|rfl
    · simp [h0,h0']
    · simpa [h0'] using h2 hw
    norm_num
    rw [h4 hw',h2 hw]
    ring
  by_cases hw' : h ≤ w
  · have h0 : (-w).toNat=0 := by omega
    have h0' : ((h:ℤ)-w).toNat=0 := by omega
    rw [ite_eq_right hw,ite_eq_left hw']
    rcases row3_cases k hk with rfl|rfl|rfl
    · simp only [h1 (by omega),h3 hw']
      norm_num [mul_assoc]
    · simpa [h0] using h3 hw'
    norm_num [h0,h0']
  have h0 : (-w).toNat=0 := by omega
  have h0' : (w-h).toNat=0 := by omega
  rw [ite_eq_right hw,ite_eq_right hw']
  rcases row3_cases k hk with rfl|rfl|rfl
  · simpa [h0'] using h1 (by omega)
  · simp [h0,h0']
  norm_num [h0]
  exact h4 (by omega)

theorem pivot_zero (h : ℕ) (d : ℤ) (hd : d ≤ 0) (X : Track) :
    pivot h d X 0 = X 0 0 := by simp [pivot,hd]

theorem pivot_one (h : ℕ) (hh : 0 < h) (X : Track) :
    pivot h 0 X 1 = X 2 1 := by simp [pivot,hh.ne']

theorem pivot_right (h : ℕ) (hh : 0 < h) (d i : ℤ) (hd : h ≤ (h:ℤ)*i+d) (X : Track) :
    pivot h d X i = X 2 i := by
  rw [pivot,ite_eq_right (by omega),ite_eq_left hd]

theorem regular_pair {A : Packed.Grid} {U : Taper} {h r j : ℕ} {n : ℤ}
    {B : Domain} (hr : (regular A U h r j n).RuledOut B)
    (hd : A.d = 2) (hj : j < 2) (hh : 0 < h) {a b : ℝ}
    (hz : UnitVec (two a b) 2) (hb : B.Allows (two a b)) {X Y : Track}
    (hf : ∀ k < 3, Fits (A.h/5) c₀ (X k) (Y k) (fun _ => 0))
    (hx : Movement a b h 0 X) (hy : Movement a b h (-r) Y)
    (h0 : X 0 0 = 1) (h1 : X 2 1 = 1) (h2 : Y 0 0 = 1)
    (h3 : ‖row3 (pivot h 0 X) (pivot h (-r) Y) (pivot h (-r) Y) j n‖ = 1) : False := by
  exact match_pair hr hd hj hz hb hf hx.factors hy.factors
    ((pivot_zero h _ le_rfl X).trans h0) ((pivot_one h hh X).trans h1)
    ((pivot_zero h _ (by omega) Y).trans h2) h3

theorem regular_triple {A : Packed.Grid} {U : Taper} {B : Domain}
    (hr : (regular A U 1 1 2 0).RuledOut B) (hd : A.d = 3) {a b : ℝ}
    (hz : UnitVec (two a b) 2) (hb : B.Allows (two a b)) {X Y Z : Track}
    (hf : ∀ k < 3, Fits (A.h/5) c₀ (X k) (Y k) (Z k))
    (hx : Movement a b 1 0 X) (hy : Movement a b 1 (-1) Y) (hw : Movement a b 1 2 Z)
    (h0 : X 0 0 = 1) (h1 : X 2 1 = 1) (h2 : Y 0 0 = 1) (h3 : Z 2 0 = 1) : False := by
  exact match_triple hr hd hz hb hf hx.factors hy.factors hw.factors
    ((pivot_zero 1 _ le_rfl X).trans h0) ((pivot_one 1 (by decide) X).trans h1)
    ((pivot_zero 1 _ (by omega) Y).trans h2) h3

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box Packed

theorem within_multiple {D n k : ℤ} (hD : 0 < D) (hn : 0 < n) (ht : n < D*k)
    (hd : D ∣ n) : ∃ i : ℤ, n = D*i ∧ 0 < i ∧ i < k := by
  obtain ⟨i,hi⟩ := hd
  refine ⟨i,hi,pos_of_mul_pos_right (hi ▸ hn) hD.le,
    lt_of_mul_lt_mul_left (hi ▸ ht) hD.le⟩

theorem small_ndvd {D n : ℤ} (h : 0 < n) (hu : n < D) : ¬ D ∣ n :=
  fun hd => hu.not_ge (Int.le_of_dvd h hd)

theorem in_unit {x : ℝ} (hx : 0 < x) (hx' : x < 1) {m : ℤ} (hm : 0 ≤ m) :
    0 < x^m ∧ x^m ≤ 1 := ⟨zpow_pos hx m,zpow_le_one₀ hx hx'.le hm⟩

theorem zpow_cmp {x : ℝ} (hx : 0 < x) (hx' : x < 1) {m p : ℤ} (r : ℕ)
    (h : p ≤ m*r) : (x^m)^(2*r) ≤ (x^p)^2 := by
  rw [Nat.mul_comm,pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← zpow_natCast,← zpow_mul]
  exact zpow_le_zpow_right_of_le_one₀ hx hx'.le h

namespace Trio
variable (T : Trio)

theorem scale_unit {m : ℤ} (hm : 0 ≤ m) : UnitVec (two (T.a^m) (T.b^m)) 2 :=
  two_unit (zpow_pos T.ha _).le (zpow_le_one₀ T.ha T.la.le hm)
    (zpow_pos T.hb _).le (zpow_le_one₀ T.hb T.lb.le hm)

theorem scale_energy {m : ℤ} {h r : ℕ} (hp : T.p ≤ m*r) (hq : T.q ≤ m*h) :
    (T.a^m)^(2*r) + (T.b^m)^(2*h) ≤ c₀^2-2 :=
  (add_le_add (zpow_cmp T.ha T.la r hp) (zpow_cmp T.hb T.lb h hq)).trans T.power

theorem scale_f {m : ℤ} {h : ℕ} (hD : T.D=m*h) :
    Movement (T.a^m) (T.b^m) h 0 T.f :=
  (T.f_flow.scaled m h 0 hD (by ring)).moves (zpow_pos T.ha _) (zpow_pos T.hb _)

theorem scale_g {m : ℤ} {h r : ℕ} (hD : T.D=m*h) (hp : T.p ≤ m*r) :
    Movement (T.a^m) (T.b^m) h (-r) (T.g (m*r)) :=
  ((T.g_flow hp).scaled m h (-r) hD (by ring)).moves (zpow_pos T.ha _) (zpow_pos T.hb _)

theorem drop {A : Grid} {U : Taper} {h r : ℕ}
    (hr : (regular A U h r 0 2).RuledOut ⟨2*r,2*h,false,false⟩)
    (hd : A.d = 2) (hh : 0 < h) {m : ℤ} (hm : 0 < m) (hD : T.D=m*h)
    (hp : T.p ≤ m*r) (hq : T.q = T.D)
    (hf : ∀ k < 3, Fits (A.h/5) c₀ (T.f k) (T.g (m*r) k) (fun _ => 0)) : False := by
  have he := T.scale_energy hp (h := h) (by omega)
  refine regular_pair hr hd (by decide) hh (T.scale_unit hm.le)
    ⟨he,by simp,by simp⟩ hf (T.scale_f hD) (T.scale_g hD hp)
    T.f_zero T.f_one (T.g_zero _) ?_
  change ‖pivot (h:ℤ) 0 T.f 2‖ = 1
  rw [pivot_right h hh _ _ (by omega)]
  exact T.f_anchor hq

theorem rich {A : Grid} {U : Taper}
    (hr : (regular A U 1 1 2 0).RuledOut domainS) (hd : A.d = 3) (hh : A.h = 0)
    (hp : T.p < T.D) (hq : T.q < T.D) (hn : ¬ T.D ∣ T.p+T.q)
    (ho : T.a^T.D ≤ T.b^T.D) : False := by
  have hf (k : ℕ) (hk : k < 3) : Fits (A.h/5) c₀ (T.f k)
      (T.g T.D k) (T.h T.D k) := by
    rw [hh,Nat.cast_zero,zero_div]
    exact T.distinct hp.le hq.le (small_ndvd T.hp hp) (small_ndvd T.hq hq) hn hk
  have he : (T.a^T.D)^2+(T.b^T.D)^2 ≤ c₀^2-2 := by
    simpa using T.scale_energy (r := 1) (h := 1) (m := T.D) (by simpa using hp.le)
      (by simpa using hq.le)
  refine regular_triple hr hd (T.scale_unit T.hD.le) ⟨he,fun _ => ho,by simp [domainS]⟩ hf
    (T.scale_f (by norm_num)) ?_ ?_ T.f_zero T.f_one (T.g_zero _) (T.h_zero _)
  · exact ((T.g_flow hp.le).scaled T.D 1 (-1) (by ring) (by ring)).moves
      (zpow_pos T.ha _) (zpow_pos T.hb _)
  exact ((T.h_flow hq.le).scaled T.D 1 2 (by ring) (by ring)).moves
    (zpow_pos T.ha _) (zpow_pos T.hb _)

end Trio
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box

def jointPoint (a b : ℝ) (p q : ℤ) := four (a^p) (b^q) (a^(q-p)) (b^p)

theorem joint_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {D p q : ℤ} (hs : p+q=D) {X : Track} (hf : Flow a b D 0 X) :
    Factors 4 (jointPoint a b p q) (fun k => joint k 0) X (pivot 1 0 X) := by
  have h1 := ((hf.scaled D 1 0 (by ring) (by ring)).moves
    (zpow_pos ha _) (zpow_pos hb _)).factors
  intro n
  refine ⟨(h1 n).1,fun k hk => ?_⟩
  rw [(h1 n).2 k hk]
  have ha' : a^D = (a^p)^2*a^(q-p) := by
    rw [sq,← zpow_add₀ ha.ne',← zpow_add₀ ha.ne',show p+p+(q-p)=D by omega]
  have hb' : b^D = b^q*b^p := by rw [← zpow_add₀ hb.ne',show q+p=D by omega]
  simp only [jointPoint,joint,rows,↓reduceIte,Int.natCast_one,one_mul,add_zero,
    two_value,four_value,ha',hb',mul_pow,← pow_mul]
  ring

theorem first_pair {a : ℝ} (ha : 0 < a) (p q i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (((a^p)^i.toNat * (a^q)^j.toNat:ℝ):ℂ) = (a:ℂ)^(p*i+q*j) := by
  rw [← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj,
    ← zpow_mul,← zpow_mul,← zpow_add₀ ha.ne',Complex.ofReal_zpow]

theorem mixed_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q i j l m : ℤ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    (((a^p)^i.toNat * (b^q)^j.toNat * (a^(q-p))^l.toNat * (b^p)^m.toNat:ℝ):ℂ) =
      (a:ℂ)^(p*i+(q-p)*l) * (b:ℂ)^(q*j+p*m) := by
  rw [← first_pair ha _ _ _ _ hi hl,← first_pair hb _ _ _ _ hj hm,← Complex.ofReal_mul]
  congr 1
  ring

theorem joint_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {D p q : ℤ} (hs : p+q=D) (hp : 0 < p) (hq : 0 < q)
    {Y : Track} (hy : Flow a b D (-p) Y) :
    Factors 4 (jointPoint a b p q) (fun k => joint k 1) Y (pivot D (-p) Y) := by
  intro n
  have hD : 0 < D := by omega
  refine ⟨by unfold pivot; apply hy.bound; split_ifs <;> decide,fun k hk => ?_⟩
  have h0 := hy.first n
  have h1 := hy.last n
  have h2 := equation_rev ha h0
  have h3 := equation_rev hb h1
  by_cases hl : n ≤ 0
  · have he : D*n + -p ≤ 0 := by have := mul_nonpos_of_nonneg_of_nonpos hD.le hl; omega
    have ea : p*(1-2*n)+(q-p)*(-n) = -(D*n + -p) := by rw [← hs]; ring
    have eb : q*(1-n)+p*(2-n) = -(D*n + -p-D) := by rw [← hs]; ring
    rcases row3_cases k hk with rfl|rfl|rfl
    · norm_num [pivot,he,joint,hl,jointPoint,four_value]
    · norm_num only [pivot,he,joint,hl,jointPoint,four_value,↓reduceIte,one_ne_zero,
        pow_zero,mul_one]
      rw [first_pair ha p (q-p) (1-2*n) (-n) (by omega) (by omega),ea,h2]
    norm_num only [pivot,he,joint,hl,jointPoint,four_value,↓reduceIte,one_ne_zero,
      OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one]
    rw [mixed_pair ha hb p q (1-2*n) (1-n) (-n) (2-n) (by omega) (by omega)
      (by omega) (by omega),ea,eb,h3,h2]
    ring
  by_cases hm : n = 1
  · subst n
    have hs' : ¬ D * 1 + -p ≤ 0 := by omega
    have ht : ¬ D ≤ D * 1 + -p := by omega
    have he : pivot D (-p) Y 1 = Y 1 1 := by rw [pivot,ite_eq_right hs',ite_eq_right ht]
    rw [he]
    rcases row3_cases k hk with rfl|rfl|rfl
    · norm_num [joint,jointPoint,four_value,← zpow_add₀ ha.ne']
      rwa [show D*1 + -p = q by omega] at h0
    · norm_num [joint,jointPoint,four_value]
    norm_num [joint,jointPoint,four_value]
    simpa only [show -(D*1 + -p-D)=p by ring] using h3
  have hn : 2 ≤ n := by omega
  have he : D ≤ D*n + -p := by have := mul_le_mul_of_nonneg_left hn hD.le; omega
  have ht : ¬ D*n + -p ≤ 0 := by omega
  have ea : p*(2*n-1)+(q-p)*n = D*n + -p := by rw [← hs]; ring
  have eb : q*(n-1)+p*(n-2) = D*n + -p-D := by rw [← hs]; ring
  rcases row3_cases k hk with rfl|rfl|rfl
  · simp only [pivot,he,ht,joint,hl,hm,jointPoint,four_value,↓reduceIte,one_ne_zero]
    rw [mixed_pair ha hb p q (2*n-1) (n-1) n (n-2) (by omega) (by omega)
      (by omega) (by omega),ea,eb,h0,h1,mul_assoc]
  · simp only [pivot,he,ht,joint,hl,hm,jointPoint,four_value,↓reduceIte,one_ne_zero,
      pow_zero,mul_one,one_mul]
    rw [first_pair hb q p (n-1) (n-2) (by omega) (by omega),eb,h1]
  norm_num [pivot,he,ht,joint,hl,hm,jointPoint,four_value]

end MaxTerm513
end
