import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Ref939

theorem Full.left {m n : ℕ} (h : Full (m*n)) (cp : m.Coprime n) : Full m := by
  refine ⟨Nat.pos_of_mul_pos_right h.1, ?_⟩
  intro p hp hd
  exact ((cp.coprime_dvd_left hd).pow_left 4).dvd_of_dvd_mul_right
    (h.2 p hp (dvd_mul_of_dvd_left hd n))

def SqPair : Prop :=
  ∃ o n : ℕ, o % 2 = 1 ∧ n % 2 = 0 ∧ o < 2^37 ∧ n < 2^39 ∧ Rep o ∧ Rep n ∧
    o.Coprime n ∧ Full ((o-n/4+(n/4-o))^2) ∧
    ∃ w k : ℕ, 0 < w ∧ 0 < k ∧ w^3*k^2 = o+n/4 ∧
      (o+n/4) % 2 = 1 ∧ (o+n/4)^10*w^21 < 2^369

private theorem sq_build {o d w k t v : ℕ} (od : o % 2 = 1)
    (prod : Full (o * (4*d))) (h : o.Coprime d) (sq : Full (t^2))
    (eq : o+d=v) (et : o-d+(d-o)=t)
    (hw : 0 < w) (hk : 0 < k) (he : w^3*k^2 = v)
    (hv : v % 2 = 1) (small : v < 2^37) (weight : v^10*w^21 < 2^369) : SqPair := by
  have h2 : o.Coprime 2 := Nat.coprime_two_right.mpr ⟨o/2, by omega⟩
  have hp : o.Coprime (4*d) := (h2.pow_right 2).mul_right h
  have f := prod.left hp
  rw [mul_comm] at prod
  have g := prod.left hp.symm
  refine ⟨o,4*d,od,by omega,by omega,by omega,f.rep,g.rep,hp,?_⟩
  rw [show 4*d/4 = d by omega,et,eq]
  exact ⟨sq,w,k,hw,hk,he,hv,weight⟩

theorem sqSplit {e w k t v : ℕ} (s : Sum (t^2) e (v^2)) (ht : t % 2 = 1)
    (hw : 0 < w) (hk : 0 < k) (he : w^3*k^2 = v)
    (hv : v % 2 = 1) (small : v < 2^37) (weight : v^10*w^21 < 2^369) : SqPair := by
  have ht2 := s.eq
  have hpos := s.fb.1
  have lt : t < v := lt_of_not_ge fun le => by
    have q := Nat.pow_le_pow_left le 2
    omega
  let i := (v-t)/2
  let j := (v+t)/2
  have hij : i+j=v := by unfold i j; omega
  have tj : i+t=j := by unfold i j; omega
  have eij : e = i * (4*j) := by
    rw [← hij,← tj] at ht2
    rw [← tj]
    nlinarith only [ht2]
  have cp : i.Coprime j := by
    apply Nat.coprime_of_dvd
    intro p hp pi pj
    have pt : p ∣ t := by
      rw [← tj] at pj
      exact (Nat.dvd_add_iff_right pi).mpr pj
    have pe : p ∣ e := eij.symm ▸ dvd_mul_of_dvd_left pi _
    have hd := Nat.dvd_gcd (dvd_pow pt (by decide : 2 ≠ 0)) pe
    rw [s.cop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have f := s.fb
  rw [eij] at f
  by_cases hi : i % 2 = 1
  · exact sq_build hi f cp s.fa hij (by omega) hw hk he hv small weight
  · rw [show i*(4*j) = j*(4*i) by ring] at f
    exact sq_build (by omega) f cp.symm s.fa (by omega) (by omega) hw hk he hv small weight

end Ref939

namespace Ref939.Roots

def cap (v : ℕ) : ℕ := bif (v.mod 2).beq 1 then 2^369 else 2^306

def tall (o n : ℕ) : ℕ :=
  bif (n.mod 2).beq 0 then o.add (n.div 4) else (o.add n).div 2

def short (o n : ℕ) : ℕ :=
  bif (n.mod 2).beq 0 then (o.sub (n.div 4)).add ((n.div 4).sub o) else (n.sub o).div 2

def Pair : Prop :=
  ∃ o n : ℕ, o % 2 = 1 ∧ o < 2^38 ∧ n < 2^39 ∧ (n % 2 = 1 → o < n ∧ n < 2^38) ∧
    Rep o ∧ Rep n ∧ o.Coprime n ∧ Full ((short o n)^2) ∧ tall o n < 2^37 ∧
    ∃ w k : ℕ, 0 < w ∧ 0 < k ∧ w^3*k^2 = tall o n ∧ (tall o n)^10*w^21 < cap (tall o n)

theorem cap_odd {v : ℕ} (h : v % 2 = 1) : cap v = 2^369 := by
  have a : (v.mod 2).beq 1 := Nat.beq_eq.mpr h
  unfold cap
  rw [a]
  rfl

theorem cap_even {v : ℕ} (h : v % 2 = 0) : cap v = 2^306 := by
  have a : (v.mod 2).beq 1 = false := by
    change (v % 2).beq 1 = false
    rw [h]
    rfl
  unfold cap
  rw [a]
  rfl

theorem splitOdd (h : SqPair) : Pair := by
  obtain ⟨o,n,ho,hn,lo,ln,fo,fn,co,ft,w,k,hw,hk,e,vod,wt⟩ := h
  refine ⟨o,n,ho,by omega,ln,by omega,fo,fn,co,?_⟩
  have bit : (n.mod 2).beq 0 := Nat.beq_eq.mpr hn
  simp only [short,tall,bit,Bool.cond_true]
  change Full ((o-n/4+(n/4-o))^2) ∧ o+n/4 < 2^37 ∧ _
  refine ⟨ft,?_,w,k,hw,hk,e,?_⟩
  · by_contra! hl
    have h1 : (2^37:ℕ)^10 ≤ (o+n/4)^10 * w^21 :=
      (Nat.pow_le_pow_left hl _).trans (Nat.le_mul_of_pos_right _ (pow_pos hw _))
    exact (by decide +kernel : ¬ (2^37:ℕ)^10 < 2^369) (h1.trans_lt wt)
  · change (o+n/4)^10*w^21 < cap (o+n/4)
    rwa [cap_odd vod]

theorem split {e w k t v : ℕ} (s : Sum (t^2) e (v^2))
    (hw : 0 < w) (hk : 0 < k) (he : w^3*k^2 = v)
    (small : v < 2^37) (weight : v^10*w^21 < cap v) : Pair := by
  have ht2 := s.eq
  have hpos := s.fb.1
  have tpos : 0 < t := Nat.pos_of_ne_zero fun h => by
    have a := s.fa.1
    simp [h] at a
  have lt : t < v := lt_of_not_ge fun le => by
    have q := Nat.pow_le_pow_left le 2
    omega
  by_cases h : t % 2 = 1 ∧ v % 2 = 1
  · rw [cap_odd h.2] at weight
    exact splitOdd (sqSplit s h.1 hw hk he h.2 small weight)
  have both : ¬ (t % 2 = 0 ∧ v % 2 = 0) := by
    intro heven
    have t2 : 2 ∣ t^2 := dvd_pow (show 2 ∣ t by omega) (by decide)
    have v2 : 2 ∣ v^2 := dvd_pow (show 2 ∣ v by omega) (by decide)
    have hd := Nat.dvd_gcd t2 (show 2 ∣ e by omega)
    rw [s.cop.gcd_eq_one] at hd
    omega
  let i := v-t
  let j := v+t
  have hi : i % 2 = 1 := by unfold i; omega
  have hj : j % 2 = 1 := by unfold j; omega
  have hij : i+2*t=j := by unfold i j; omega
  have eij : e = i*j := by
    have eq : v=i+t := by unfold i; omega
    rw [← hij]
    rw [eq] at ht2
    nlinarith only [ht2]
  have cp : i.Coprime j := by
    apply Nat.coprime_of_dvd
    intro p hp pi pj
    rw [← hij] at pj
    have pt2 := (Nat.dvd_add_iff_right pi).mpr pj
    have pc : p.Coprime 2 :=
      (Nat.coprime_two_right.mpr (show Odd i from ⟨i/2, by omega⟩)).coprime_dvd_left pi
    have pt := pc.dvd_of_dvd_mul_left pt2
    have pe : p ∣ e := eij.symm ▸ dvd_mul_of_dvd_left pi _
    have hd := Nat.dvd_gcd (dvd_pow pt (by decide : 2 ≠ 0)) pe
    rw [s.cop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have f := s.fb
  rw [eij] at f
  have g := f.left cp
  rw [mul_comm] at f
  have fi : i < 2^38 := by unfold i; omega
  have fj : j < 2^38 := by unfold j; omega
  refine ⟨i,j,hi,fi,by omega,by omega,g.rep,(f.left cp.symm).rep,cp,?_⟩
  have bit : (j.mod 2).beq 0 = false := by
    change (j % 2).beq 0 = false
    rw [hj]
    rfl
  have a : short i j = t := by
    simp only [short,bit,Bool.cond_false]
    change (j-i)/2 = t
    omega
  have b : tall i j = v := by
    simp only [tall,bit,Bool.cond_false]
    change (i+j)/2 = v
    unfold i j
    omega
  rw [a,b]
  exact ⟨s.fa,small,w,k,hw,hk,he,weight⟩

end Ref939.Roots

namespace Ref939

def checkAll (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun i prev => f i && prev)

theorem checkAll_ok {f : ℕ → Bool} {n i : ℕ} (h : checkAll f n) (hi : i < n) :
    f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && checkAll f n) = true at h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|l
    · exact (Bool.and_eq_true _ _).mp h |>.1
    · exact ih ((Bool.and_eq_true _ _).mp h).2 l

namespace Cert
variable (t : Cert)

def good (x y z : ℕ) : Bool :=
  y.ble x || !(t.test z) || !((x.gcd y).beq 1)

def line (r i : ℕ) : Bool :=
  let x := t.row r i
  let s := 16-r
  checkAll (fun j => let y := t.row r j; t.good x y (y.sub x)) (t.size r) &&
  checkAll (fun j => let y := t.row s j; t.good x y (x.add y)) (t.size s)

def segment (r lo len : ℕ) : Bool :=
  checkAll (fun i => t.line r (lo+i)) len

def Blocks (r : ℕ) : ℕ → ℕ → ℕ → Prop :=
  Nat.rec (fun lo len => t.segment r lo len = true)
    (fun _ next lo len => next lo (len/2) ∧ next (lo+len/2) (len-len/2))

theorem blocks_ok {r lo len i dep : ℕ} (h : t.Blocks r dep lo len)
    (a : lo ≤ i) (b : i < lo+len) : t.line r i := by
  induction dep generalizing lo len with
  | zero =>
    have H := checkAll_ok (i := i-lo) (show t.segment r lo len from h) (by omega)
    simpa only [Nat.add_sub_of_le a] using H
  | succ dep ih =>
    change t.Blocks r dep lo (len/2) ∧ t.Blocks r dep (lo+len/2) (len-len/2) at h
    rcases lt_or_ge i (lo+len/2) with l|l
    · exact ih h.1 a l
    · exact ih h.2 l (by omega)

theorem conflict {x y z : ℕ} (lt : x < y) (cp : x.Coprime y)
    (hit : t.test z) (ck : t.good x y z) : False := by
  have l : y.ble x = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact lt.not_ge (Nat.le_of_ble_eq_true e)
  unfold good at ck
  rw [l,hit,cp.gcd_eq_one] at ck
  contradiction

theorem safe {bits : ℕ} (hc : cover bits t.accepts)
    (lines : ∀ r : ℕ, r < 16 → r % 2 = 1 → ∀ i : ℕ, i < t.size r → t.line r i) :
    ¬ OddPair (2^bits) := by
  rintro ⟨x,y,z,lt,hy,hz,ox,oy,ez,cp,rx,ry,rz,e⟩
  obtain ⟨i,hi,xi⟩ := t.has (cover_ok hc rx (lt.trans hy)) ox
  obtain ⟨j,hj,yj⟩ := t.has (cover_ok hc ry hy) oy
  have hit := t.hits (cover_ok hc rz hz) ez
  have h := lines (x % 16) (by omega) (by omega) i hi
  simp only [line, Bool.and_eq_true, xi] at h
  apply t.conflict lt cp hit
  rcases e with e|e
  · have r : y % 16 = 16 - x % 16 := by omega
    rw [r] at hj yj
    have k := checkAll_ok h.2 hj
    rw [yj] at k
    rw [← e]
    exact k
  · have r : y % 16 = x % 16 := by omega
    rw [r] at hj yj
    have k := checkAll_ok h.1 hj
    rw [yj] at k
    rw [show z = y-x by omega]
    exact k

end Cert
end Ref939

namespace Ref939.Roots

def qrMask : ℕ := 0x20004801040020020000820844200005008020048100004300241800300000100a0000402100030404084000080520480100800086000820004000102010000080c20106400800010012084010024100810800100084010022002020000194020880520002000c108020208a010000010041088200440010400002200401208442040018080200411002001002018213

def qr (n : ℕ) : Bool := ((qrMask.shiftRight (n.mod 1155)).land 1).beq 1

def sq (n : ℕ) : Bool :=
  qr n && ((findIx (fun i => i.mul i) n 19 0).pow 2).beq n

theorem seek {b i k : ℕ} (hl : i ≤ k) (hu : k < i+2^b) :
    findIx (fun j => j.mul j) (k^2) b i = k := by
  induction b generalizing i with
  | zero =>
    change i = k
    simp at hu
    omega
  | succ b ih =>
    change findIx (fun j => j.mul j) (k^2) b
      (bif ((i+(1 <<< b))*(i+(1 <<< b))).ble (k^2) then i+(1 <<< b) else i) = k
    rw [Nat.shiftLeft_eq,one_mul]
    rw [pow_succ] at hu
    by_cases h : i+2^b ≤ k
    · have yes : ((i+2^b)*(i+2^b)).ble (k^2) :=
        Nat.ble_eq.mpr (by rw [pow_two]; exact Nat.mul_le_mul h h)
      rw [yes,Bool.cond_true]
      exact ih h (by omega)
    · have no : ((i+2^b)*(i+2^b)).ble (k^2) = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        have l := Nat.le_of_ble_eq_true e
        rw [← pow_two] at l
        exact (Nat.pow_lt_pow_left (lt_of_not_ge h) (by decide : 2 ≠ 0)).not_ge l
      rw [no,Bool.cond_false]
      exact ih hl (by omega)

theorem qrChecked : checkAll (fun i => qr (i^2)) 1155 := by decide +kernel

theorem sq_ok {k : ℕ} (small : k^2 < 2^37) : sq (k^2) := by
  have low : k < 0+2^19 := by
    by_contra! e
    exact small.not_ge (le_trans (by decide : 2^37 ≤ (0+2^19:ℕ)^2) (Nat.pow_le_pow_left e _))
  have hr := checkAll_ok qrChecked (Nat.mod_lt k (by decide : 0 < 1155))
  have h : qr (k^2) := by
    unfold qr at *
    change ((qrMask.shiftRight ((k % 1155)^2 % 1155)).land 1).beq 1 = true at hr
    change ((qrMask.shiftRight (k^2 % 1155)).land 1).beq 1 = true
    rwa [Nat.pow_mod]
  unfold sq
  rw [h,seek (Nat.zero_le k) low]
  exact Nat.beq_eq.mpr rfl

def scan (v step : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ => false) fun _ next j =>
    !((cap v).ble ((v.pow 10).mul (j.pow 21))) &&
    (((v.mod (j.pow 3)).beq 0 && sq (v.div (j.pow 3))) || next (j.add step))

def can (v : ℕ) : Bool :=
  bif (v.mod 2).beq 1 then scan v 8 160 (v.mod 8) else scan v 1 160 1

theorem scan_ok {v step b j w k : ℕ} (hw : 0 < w) (he : w^3*k^2 = v) (hs : v < 2^37)
    (wt : v^10*w^21 < cap v) (reach : ∃ i < b, j+i*step=w) : scan v step b j := by
  induction b generalizing j with
  | zero => obtain ⟨i,hi,_⟩ := reach; omega
  | succ b ih =>
    obtain ⟨i,hi,eq⟩ := reach
    have le : j ≤ w := by omega
    have lt := lt_of_le_of_lt (Nat.mul_le_mul_left (v^10) (Nat.pow_le_pow_left le 21)) wt
    have chk : (cap v).ble ((v.pow 10).mul (j.pow 21)) = false :=
      Bool.eq_false_iff.mpr fun h => lt.not_ge (Nat.le_of_ble_eq_true h)
    change (!((cap v).ble ((v.pow 10).mul (j.pow 21))) &&
      (((v.mod (j.pow 3)).beq 0 && sq (v.div (j.pow 3))) || scan v step b (j.add step))) = true
    rw [chk]
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨rfl,(Bool.or_eq_true _ _).mpr ?_⟩
    cases i with
    | zero =>
      simp only [zero_mul,add_zero] at eq
      subst j
      left
      have hd : w^3 ∣ v := ⟨k^2,he.symm⟩
      have hs' := (Nat.le_mul_of_pos_left (k^2) (pow_pos hw 3)).trans_lt (he.trans_lt hs)
      have et : v / w^3 = k^2 := by rw [← he,Nat.mul_div_cancel_left _ (pow_pos hw _)]
      apply (Bool.and_eq_true _ _).mpr
      refine ⟨Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd),?_⟩
      exact (congrArg sq et).trans (sq_ok hs')
    | succ i =>
      right
      rw [Nat.succ_mul] at eq
      exact ih ⟨i,by omega,show j+step+i*step=w by omega⟩

theorem odd_cube {w k : ℕ} (h : (w^3*k^2) % 2=1) : (w^3*k^2) % 8 = w % 8 := by
  have all : ∀ i j : Fin 8, (i.val^3*j.val^2) % 8 % 2=1 → (i.val^3*j.val^2) % 8=i.val := by
    decide +kernel
  have eq : (w^3*k^2) % 8 = ((w % 8)^3*(k % 8)^2) % 8 := by
    rw [Nat.mul_mod,Nat.pow_mod,Nat.pow_mod k,← Nat.mul_mod]
  have he := all ⟨w % 8,by omega⟩ ⟨k % 8,by omega⟩
  rw [eq]
  apply he
  change ((w % 8)^3*(k % 8)^2) % 8 % 2=1
  rw [← eq]
  omega

theorem can_ok {v w k : ℕ} (hw : 0 < w) (hk : 0 < k) (he : w^3*k^2 = v)
    (small : v < 2^37) (weight : v^10*w^21 < cap v) : can v := by
  have bound : cap v ≤ 2^369 := by
    rcases (by omega : v % 2=1 ∨ v % 2=0) with h|h
    · rw [cap_odd h]
    · rw [cap_even h]; decide +kernel
  have le : w^3 ≤ v := (Nat.le_mul_of_pos_right _ (pow_pos hk _)).trans_eq he
  have lim : w < 160 := by
    have hl : w^51 ≤ v^10*w^21 := by
      rw [show 51 = 3*10+21 by decide,pow_add,pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
    by_contra! high
    exact (by decide +kernel : ¬ (160:ℕ)^51 < 2^369)
      (((Nat.pow_le_pow_left high _).trans hl).trans_lt (weight.trans_le bound))
  unfold can
  cases bit : (v.mod 2).beq 1 with
  | false =>
    exact scan_ok (b:=160) (j:=1) (step:=1) hw he small weight ⟨w-1,by omega,by omega⟩
  | true =>
    have hv : v % 2=1 := Nat.beq_eq.mp bit
    have odd : v % 8=w % 8 := by rw [← he] at hv ⊢; exact odd_cube hv
    exact scan_ok (b:=160) (j:=v % 8) (step:=8) hw he small weight ⟨w/8,by omega,by omega⟩

def testPrime (p t : ℕ) : Bool := !((t.mod p).beq 0) || ((t.pow 2).mod (p.pow 4)).beq 0

theorem test_ok {p t : ℕ} (hp : p.Prime) (h : Full (t^2)) : testPrime p t := by
  apply (Bool.or_eq_true _ _).mpr
  by_cases hd : p ∣ t
  · exact Or.inr (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (h.2 p hp (dvd_pow hd (by decide)))))
  · left
    cases bit : (t.mod p).beq 0 with
    | false => rfl
    | true => exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp bit))).elim

def good (o n : ℕ) : Bool :=
  ((n.mod 2).beq 1 && n.ble o) || !(o.gcd n).beq 1 ||
    !(can (tall o n)) ||
    !(testPrime 2 (short o n) && testPrime 3 (short o n) &&
      testPrime 7 (short o n) && testPrime 31 (short o n))

theorem conflict {o n w k : ℕ} (ord : n % 2=1 → o < n ∧ n < 2^38)
    (cp : o.Coprime n) (h : Full ((short o n)^2)) (small : tall o n < 2^37)
    (hw : 0 < w) (hk : 0 < k) (he : w^3*k^2=tall o n)
    (wt : (tall o n)^10*w^21 < cap (tall o n)) (ok : good o n) : False := by
  have no : ((n.mod 2).beq 1 && n.ble o) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨odd,le⟩ := (Bool.and_eq_true _ _).mp e
    exact (ord (Nat.beq_eq.mp odd)).1.not_ge (Nat.le_of_ble_eq_true le)
  unfold good at ok
  rw [no,cp.gcd_eq_one,can_ok hw hk he small wt,test_ok Nat.prime_two h,
    test_ok Nat.prime_three h,test_ok (by decide : Nat.Prime 7) h,
    test_ok (by decide : Nat.Prime 31) h] at ok
  contradiction

end Ref939.Roots

namespace Ref939.Roots

structure Table where
  odd : ℕ
  all : ℕ
  row : ℕ → ℕ

namespace Table
variable (t : Table)

def accept (n : ℕ) : Bool :=
  let odd := (n.mod 2).beq 1
  let lo := bif odd then 0 else t.odd
  let hi := bif odd then t.odd else t.all
  let i := findIx (fun j => bif hi.ble j then n+1 else t.row j) n 13 lo
  (odd && Nat.ble (2^38) n) || ((i.add 1).ble hi && (t.row i).beq n)

def line (i : ℕ) : Bool :=
  checkAll (fun j => good (t.row i) (t.row j)) t.all

def seg (lo len : ℕ) : Bool :=
  checkAll (fun j => t.line (lo+j)) len

def Blocks : ℕ → ℕ → ℕ → Prop :=
  Nat.rec (fun lo len => t.seg lo len = true)
    (fun _ next lo len => next lo (len/2) ∧ next (lo+len/2) (len-len/2))

theorem from_blocks {b lo len i : ℕ} (h : t.Blocks b lo len)
    (low : lo ≤ i) (hi : i < lo+len) : t.line i := by
  induction b generalizing lo len with
  | zero =>
    have l := checkAll_ok (i:=i-lo) (show t.seg lo len from h) (by omega)
    simpa only [Nat.add_sub_of_le low] using l
  | succ b ih =>
    change t.Blocks b lo (len/2) ∧ t.Blocks b (lo+len/2) (len-len/2) at h
    rcases lt_or_ge i (lo+len/2) with p|p
    · exact ih h.1 low p
    · exact ih h.2 p (by omega)

theorem has {n : ℕ} (ok : t.accept n) (r : n % 2=1 → n < 2^38) :
    ∃ i, i < (bif (n.mod 2).beq 1 then t.odd else t.all) ∧ t.row i=n := by
  unfold accept at ok
  dsimp only at ok
  rcases (Bool.or_eq_true _ _).mp ok with skip | kept
  · obtain ⟨od,hi⟩ := (Bool.and_eq_true _ _).mp skip
    exact ((r (Nat.beq_eq.mp od)).not_ge (Nat.le_of_ble_eq_true hi)).elim
  · obtain ⟨hi,e⟩ := (Bool.and_eq_true _ _).mp kept
    exact ⟨_,Nat.le_of_ble_eq_true hi,Nat.beq_eq.mp e⟩

theorem safe (s : t.odd ≤ t.all) (cov : cover 39 t.accept)
    (rows : ∀ i, i < t.odd → t.line i) : ¬ Pair := by
  rintro ⟨o,n,odd,lo,ln,ord,fo,fn,cp,ft,lv,w,k,hw,hk,e,weight⟩
  obtain ⟨i,hi,io⟩ := t.has (cover_ok cov fo (by omega)) (fun _ => lo)
  obtain ⟨j,hj,jn⟩ := t.has (cover_ok cov fn ln) (fun h => (ord h).2)
  rw [show (o.mod 2).beq 1 = true from Nat.beq_eq.mpr odd,Bool.cond_true] at hi
  have ja : j < t.all := by
    cases bit : (n.mod 2).beq 1 <;> rw [bit] at hj
    · exact hj
    · exact lt_of_lt_of_le hj s
  have h := checkAll_ok (rows i hi) ja
  rw [io,jn] at h
  exact conflict ord cp ft lv hw hk e weight h

end Table
end Ref939.Roots

namespace Ref939.Roots

def data : ℕ :=
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x4d15440006386c58000bbb633000175e91e0002e395c400056e7508000a2dc8900014224c200028122dc0004a817c80009168e100011741420001e198c4000393e8a800069e6a30000d0918e00019cea44000311afb8000608f3d0000afed820001407eac000253aa0800049a6b9000091f6f20000fa48440001f28c2800039ef8b00006c93060000d0aac4000158f10800025c84300004699c200008b0bb40000ee6b280001c98f1000036105200006ad4e40000c29e9800016e5d100002b54a20000536d6c0000a62eb8000134fd900002431020000385e0400006487b80000b964f00001595a20000239c4c000040df8800006f3c900000bebc2000016a974000022290800003dcc5000005ef6200000acfec000013a8d8000025143000003fa220000072e4400000a320800001312d000001cd5200000317040000037c88000004ce3000000834e000000f424000001c9880000019a1000000186a000000258400000044580000002d900000004e200000003cc0000000288000000001 (Nat.shiftLeft 0x231800a2f1b6f00136fcf820025b7f3d40048632208008d2d931001186577600223653e400439ab84800869e711000fa03b62001eca170c0039f5b908006ff79e3000dcfa692001b6b8e840035ab1f080069967cb000d25320e0018cf57c40030e21d48005ffe6eb000b7381a20016a695a4002d43249800560b647000aa3ca0a00151b66040028e57f48004dad6810008eadfa2001187f404002110d6a8004165ef100081b3ca6000fe7789c001debbb28003bd5ee10007723776000eaa3bfc001d0878c80036a2c210006ca124a000c85ae4c0018e42588002e90edd0005a85022000b44740c00166ee7c8002ba2325000521ae8200099efd1c0012a945080025254c1000478e2d20008cc8a64001186ed68002186491000412d7c60007a2566c000f19b918001e2cc31000395ceda0006d3627c000da1d518001b152a100030780c20005c13d84000acefb880013db3e9000271f35a0004e369540009ad7d98001337b51000252b386000486b6dc0008830808000f05f010001b5e4d60003 3064)) (Nat.shiftLeft (Nat.lor 0x585ba5e200aa73842c01509ade88028ed9953005041dcb200a0316a040130c2ac080247a90eb004873274a0090db5344011ee8bcc8023c8cf5f0046e8913200899d87c4010c0fcc98020ff06f70041530fc2007c4c4c9c00f7e6990801ebb8d29003d5bd60e007a35493400effc14b801d60d1b1003939312e007127db7c00dea8988801b252cc3003532f232006964a10400cd45f7580195a051b0031da504a0063b28f0400c3aa2b88018463085002f1e3322005d37022400b8bc8a480170c523b002c803e620057a7c41400ade12b18014ff4ba10029fcdb52005242ab8c009e61bb08013b7cb1500254cf8e20049532bec008c6db2880112d42730021f9e0760043e4b6e40086b1d78801081820100204445aa003e9c677c007c74bba800f817e01001eac1f76003aaaffdc00746a528800dd4ed0d001b570dde00369221c4006d157dc800d604f7300198db6c20030a36be4005fa2e99800bf3e7a10017db34ea002cb8dc3400595a998800affacfd0015c65a960029b316440051f4 (Nat.shiftLeft 0x1eb232fe403d57ef5880795ef29900f0c5961601d892f84403aedce4b8074891db100e492010601c6e8e504036c8da8c806d6fb2c100d95975de01ae5d1b2c035c52d73806b5a6e1d00d2891d22019aacff040329c1918806485ecb900c60dff7a018bf45394030fe4bd180614a04a100bc2acd660175e5b98402e9c9cba805c3deb9300b8654ef6016e9fdb9c02ce2ecb880562eb15100a9bbc93a014ead559c029bf9c998052b3630100a2df0c920141e518cc027a9ae80804e43815b009b91ea920133e8f3040260707a88048e2eb71009184e72a011ab532cc022f4a0cd8045d16461008a8d67b60114a2850402216b74e8042d8eea10083fdd8320104d1c0a401ffc8018803efb48fb007b64015200f4c4424401db25311803b27613f007501318200df9c4d0401b7f3078803563fc11006a8eccf600d48b48f401a731da08034e4cfc100683fb7aa00ce1f1d640197b68588032eb892b00656e03ce00c95e1134018c2430180309f10210060ccd0fe00bc97c3240172e1d70802e022f31 3068)) 6136)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xd5d62f811783604502292fece2044bdf92d40891584a5810c366c510210f01d8a04127d2ca408203020081028c13f301fd335bae03f64c260c07ec3c44480fc05fc0101f4fb573203d13a4b6c07a1aca2880efc5c00701d9281ce203aef6cfb4075647ec180e6eeb64301ca415ac20390a8b7cc07191756480dddab5a101b9ca3d6a035b05b4c406a03f30c80d1bbc4d1019fa83722032cc986c406578c1b380c91209c101911597c6032120b084061cea83d80c2d385770184f5048202f3c76bc405e06688880b91601fb016ed04f1e02d7210ec405a8ff11c80b3d009a901645be4d202c5d88ef4057d6149080af81ca43015809d36a02a6df47840527d916980a3ea8ff10142ac7f3a02790edb4404d4bab0580996597230131dbc192026391c84c04c614dc080982505b5012bfb19e60252364824049b34a40809133397d011c5df3a20235c7496c04645b695808a388a4f01140d1b2602246c93c40427faebe80848978d3010854e1c2020ef7251404146b38b807f5c3a2100f7211fd2 (Nat.shiftLeft 0xda19045b32794208ad0817c4111ec44be821f649a31043ebf4d56085a275cec10a31359b821175e691041d0abd9208395b2354101e61d6081ffd869e103fa4eeb4607d99ac5040f778b43c81e944661103cbf020b6077191dac40e7e3011081cd3599df03955aac7207291f4a0c0e437888f81c36828e1037b516c3606dd2833c40d9ccd63b81aee976950356d5a3a206a155dc440cfe4ce40819ea99eed033c275172066d45bb4c0ca32c9c0818d9c6a7903127bbda2061d461b1c0c2766536817e51a7f102f190b0d205cfcefeac0b9d00cf081705a63eb02e01f382605af3107a40b49430908163010d5102c4b678c6057ba6aec40aecdac89815d16f5e502b3964c8a055b6c06240aa719488814eca7d650299abf872052c5029040a4fd4e3e81484f1843028c0c619a05101143340a162ea3081420f4a570282f7038204e0630e4409779637a812eeb0531025b238c5604a453fcdc0947b9f578125f5c6e9024be2fb42048f78378c08e95b2b0811b20d6b10234806832046159e61c08b 3068)) (Nat.shiftLeft (Nat.lor 0xa0ecaa2b3441cec0aec0839d291627073238432e0e545d88f41c8eee8d0838ce952750719b0a9be0e33043e4c1c4cfb58e8388b5528107066397a20e0c40c1341bd9f7ed2837ae5bc0d06e88707a20dc78552ec1b5cd14d483602aeaf106b83121120d3b02712c1a6354170834703051d0687f8d1f60cf71f8d4c19c80a4108338e7ae1f064bdc71620c8700776c189982a088307a43bd906018d36820bfbefcebc17e0cc7ae82fbcd098505f17239120bd047d00c177bc816582eeb010c105dbe7817e0b73aee24416afa128982ceaebe470596f130620b2adae204162e06b1582c4895f57058672378e0ae956da8415a66116482b2fb2f870565895a320abd88208c1563f44ec82a9821c610552d180b60a63f34dc414b57ae0f8292b4ee59051189cea20a09f7178413e669152827c17b24b04f1b2ca0209e04f46b413a99a739827273681504def8a56609a4e56c0412f6d5e7e8259e3d95104b340c752092b5fc5c4124d7aae882487a90650478296cc208db56434c11a133999822f59 (Nat.shiftLeft 0x4321cec2d8863d2741a50c572038b61890b0fc44304fed86c860531ec410beeecc1d2179ab57f042f19a09e185df49fc570b99a872d6172275b6442dedbba1285b1e831110b5601d662163982af5c2c6eb57d08579f934e70aeb21c2b215c4764d842b7a9033185600802ab0abdaeef12156534cd742aa6a38388553c8a6410a71f444a214a96127642948ca7d4851d8d86010a359a0aca145c71df342865e31df85028d7a010a0480eae613e40194cc279ef97c784ec1dec0509cff1bca2138c01d72c26dfe6e6384da3afa2b09ae2345021347d131e4266e74a3884b40d7f61095db9804612a354fdac252035e93849bb99c73093569074212070a1cc4234addea5846936719108c0be023a114d16c67c2288795e0845079998908a05da8721128b530c421dbc91b184394ba04108638e43ea10aa1370bc2148193f98421eabb110831a41672102bada6c420248824d84042c395507e89936420fb17de0bc1f09e0f6183de0d3fe107b1da91920f484a499c1e428be9183c82c49f1078c5bbe 3072)) 6140)) 12284)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x9b07ea6b513556e14ba2687d875444beec28e3897682670112e23d2dc2252e89640449cc87e198921907d951242a946a2245bb2ce2c486c623e389020c015b11f70896e623de5fddc4479b38e4788ea2b559b11b86bb812234423319446735843088a5cc8aa1112d86536621f6ecd0c4438691fe9886a8f50e910c04853062158d6f244428a141408849ab5355105e75b982207991a16c407130c348808c94f41100af73b161ff219548c3fe1d208887e309b3b50fc5bfa0221f103851743debe8e5887bd1af8c10f627b04fe1eb8d568543d52ea95887a497a1e30f313fe8421dd11c5b843b5461781875f99eb590eaaf9ec6e1d41c51bc43a73a7c0c874ae604ab0e70c55f3a1cb4751f4438d7ea4c6870ce12afb0e1493bd021bbc150a543775a5ddf86e7f5d1810dc10fa8a61b65bec4bc36c4c3df486d172cd790d8c3fd1a21b03defd6435437e6aa86a4c6edf10d490164f21a71cd666434706c7258683e9abe10d038c23a619c79439c4333f0966f866386ef210cbc5b9d2619787bd (Nat.shiftLeft 0xf278f2238d2bd3704716e25caf8dfa7fbe411bd85ef19e37b050ddd46e9966aac8dd01d8ae31b82074a223620e63ec46bf2c3e608d7ba3347b1ac1bd94ee35408034846908e81ab8d18b5ade119f9e0426a33e744537467996c1a18cf16ccc9b19e118f9563387e40fc466ec453de8cb26b6a291957d145a231ec25df6463b418fc08c7001ad391894ec435631071c4204610611e898c14d0ef9b181b661ba22ffb6a19645ed22d8788bc7d96639178a3cd11a2e9df653845d1da2e248b8ac7da5b16eebb5f1a2dd8dedcd45baacab108b58f4776916b109bba62d4a26743c5a20d9c968b43d792b116793ef2522cdf2be1a45897b75088b0ec7088715c9a5bbc62b8ad7f5045599d57b88ab3136ec1154d11fd3a2a990cbae454e6f20ab8a9a1ff78315081bc52229f9357dec538de7c778a70b1342714ab47fc62291ec7b0a4521673e7d8a2baa3dad144fa8d142285d0e08145097e92e289fa9dca6113d883a9c22794fe228c4ea8487ab89d227dd89139bfd9ae226e55ea7e44da83ae9b8 3068)) (Nat.shiftLeft (Nat.lor 0xc4e34a45469040943dc90f8127e3b9e5a24fb953274c9f6c10bb593d55a0ccb27545155c24e9b1ccfc49c2a91abc935fc19b6126b90c7bc24c6a25aee498d2e6e01931857fe67262630fa424b8d82eebc9656c488992ca7c5fb1256eeb89de4a0ac1544493ea5b00a92472088772477659c8247d608f7048f331915d91c08e9c492368103e8646c0745e448d4ce1da4918ff8fb15231ea1e30245ae0744c48b33e56209127aee1a12232b4180a4456e24ccc8725160b090dbfad53921b72ed9d643401215348663d695690bcd8bf912178cb782242a6103b8c8512df538907e148e6520ee76f5e641d0e069a48306c6c28904df6132920403010024072199a6c805f3cd0b9003cb58b7200247567e3fed67cb0c7f6d86e2e8fe017f8011f55dccde63e835ca1447b12a0d388f5067102f1e4c6a567a3c9235458478360b02c8efaebc26b1dd8ff99a23bac04be64773c0a8d08edb9d8ead1d88b3881e3adfaa6bcc7559750988ea97053c51d4b8587763a4fda59547475877408e75dce56b1cd (Nat.shiftLeft 0x2189b9c6364913697a8cd7a6d13186a84d94526baa9ae5cc786135b46aab5a6b294dd84cd5f4100689a94a1941b350f978ee26a15dba42cd3c9b02cb9a6b41192334998af6b268ab094d44ce9dcb89e99ceae6901338892fa32664f0e7814cbb2f9b1199738e570132983f362264feb7caecc97e2759099206c7c893232c0daa2640a84d6ccc7e885db398f3c7878331ba03f3fe630d6fb72cc60117eb8989c959c1930cfa8b4c2616cb4e444c188d037e982a72493b3020e5b1425fd64bfda4bfa57619997b9fcce312f523a363e5ea27dc0ccbb527e05797647092912e98547a2e5cdd43a90cb87e63f60970aa00e3f2e0b0d244a5af03bb504b47847c739669363a112cb9aa894658fe923424b1ad04216961ecdc20b2c34c2fa1a585d030ac4af86829a395eb5ee84b2bc3b60b225782c83804ae316731095925fffad2b1588814255d7e41384ab23ee1c59526a380f12a3dbb3706543ef57d64a7c71d4e494e1a8b3e929b0557ba253526133aca6687e3df94a995a75529432ef9f252313 3072)) 6140)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x4ac34046c29529f22f1d274a08fd0a4df62650148e40b766291891adce52148c94b9a41491577d47f7d83b228f3b7aa81d1c37937e0a34f5b39a746787212e28c4ff329151898b6e20a2eb1d14db45563499d28a84f1be6d1502bc788a287cd178544e68290d2898a9c967d130060131a23afa6b8d445d656b62885cf80d751056eb31da2098e9979440d8d862e87de735cb50e26b5e5ea1be267f21434ec1d276857f11b5fd0a7588df0a14a2f02a941c0a17be282a087df0d03e179608a0730398d14072f2906a806406972500363f0c09ff39afbd73fe59318567f5a6b1014fe72ff3449f9b9bce813eaa6dd59a7d484e71d4f98becbe89f00ebfa933dc3045a1a7b81f46bdcf6435bb789e6063a6e13c7c54d18e77e5919084ee9af9b089dc4c57ea33b5f7d33d2764dafb2c4ebf8d97029d69fc68533ab8e3db6674be5e260ce973c40089d2c06fdeb3a3e2c2f4a7400947c5ce65442fa09cb49544b938f311eaaa719e673304e2b824bfa9c05ab0c9137c5ce16066eb2cbd264dd25d3 (Nat.shiftLeft 0x5e8f6acbd874f11cbdb0e8e0baf1611249a426c21bc488e5831a20fccb06048180360ab2667a2c09a74ac0d811db6722aff20dd8495f92252a2ebf0e4d8a057ba9ccc71af6adf5db75e65be9b02bc032cd365751ba7e68ae26fc4f535c2aa4f3e2b7c4d4c2356d3e939f4ada6a730955b10eb9fc2b5ca7e06dd6ac21312cad3b0d22a55a28884216b428f01b1d67e6e8590acc1038ecb5925b1580eb1e0762a6d639431cd8ac4d0d4c2d584f7fa1b2b054aff7e5600c5f1c9abe96f6b115777c785feaeb04b2e0d5b0cb5820ab15135c6155b5f43782ab341aa79d564a74ab1aa5597c191542999291aa7bdfceb0d4e8b6db98a9c43ca65f535e195daaa5e61a002d4b82c5054a94ebd9e47529cf42742a46c1799854665d77b0a872e99d7150985cc8e29fc1809d8d3e6694728a763570a054e9d4b14029c62f622e5376b99f4ba6e4a4b2e14db31113929b51199745368d2bb00a6c3dda7b54cce1584d2995741c94531b7b14b7a617423e7b4c0773d0e697ec7f12952ed925038a5711c678b 3068)) (Nat.shiftLeft (Nat.lor 0x2000000000200000000020fe7ad45845fb9f54169bf5ed5f6717eb931a512fd269b668df759ee0a0bea4fa1bbb7cce5eae7af964f68f05f1ca19560be3008621d7bc98cedd6f693b4ea9dec4619b48bd24af77ed79b5fe04aaf366ef28c5e5cad9741bc2c2acca17795fcbaf2ef22191905ddb274470bb800e26617686b8e96aecbcc98efdd7f3d0051bad563c171751fed40d6e8b0a62545d0ac95cd1ba07f4843f7308bad602e53e710cadca78b4a04b8e4d30e7971bbfaaa02e26490d485c3044d99cb84514c20b70720e6ea2e099853b35bcabc81b8b78810ff336de6a158c2d9b637c915b29461350b62e6bc8d76b820a1f72d6cca5a0c5ad446a16bb580256d356a7b83f716d470617725a8a933448b5105746b369f9a963b6d1e2048305a19bb0261b3dd378b4166ccf3399acd59aaee059a1a3d208b34129b999661894415acab7a1108d95557b458b292c646c164e8a31432c9c0363f9d92f78de6cb2368a3eb3646a626866c84db360858fe461654b1e514f3e562fafbe5c2c (Nat.shiftLeft 0xf424000001e6000000039aa4000007262000000df220000019a1000000317040000061a8000000b64000000144000000027100000004ce3000000961000000111600000020d380000040000000007a12000000f300000001c9880000037c88000006684000000c3500000016c800000028800000004e2000000099c60000012c2000000222c00000041a70000008000000000f424000001e6000000039310000006684000000c3500000016c800000028800000004e20000000961000000111600000020000000003cc00000006684000000c3500000016c800000028800000004e20000000961000000111600000020000000003cc000000061a8000000b64000000144000000027100000004b0800000088b00000010000000001e600000002d9000000051000000009c400000010000000001e600000002d9000000051000000009c400000010000000001e60000000288000000040000000007980000000a2000000010000000001440000000200000000020000000002000000000200000 3072)) 6144)) 12288)) 24580)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x1116000000222908000041a700000081bf1000010000000001fd11000003dcc5000007a12000000f300000001cd520000039722000007262000000df22000001bcf240000334200000062e0800000c3500000017d78400002f7b1000005b20000000b54ba0000159fd8000028c820000051000000009d46c0000138800000026718000004c4b400000961000000128a180000222c0000004452100000834e0000010000000001fd11000003dcc5000007a12000000f300000001cd520000039722000007262000000df220000019a1000000317040000061a8000000bdec4000016c80000002b3fb000005190400000a2000000013a8d8000027100000004ce300000098968000012c200000025143000004458000000834e0000010000000001fd11000003d090000007980000000e6a9000001cb910000039310000006f91000000cd080000018b820000030d40000005b20000000a32080000144000000027100000004ce300000098968000012c2000000222c00000041a70000008 (Nat.shiftLeft 0x834e000001037e2000020000000003fa22000007b98a00000f424000001e600000003b9aca00007354800000e5c8800001c98f10000393100000070bc080000df22000001bcf24000036105200006ad4e40000cd08000001921ee0000317040000061a8000000c29e9800017d78400002f7b1000005cb2780000b72e8800016c80000002d52e8000056a9440000acfec00001595a2000029b6b6000053175c0000a3208000014400000002751b000004e200000009a7ec80001338c000002625a000004b080000009450c00001218810000239c4c0000445800000088a4200001069c00000206fc4000040000000007f44400000f731400001e848000003cc00000007354800000e5c8800001c98800000385e0400006f91000000de792000019a10000003243dc000062e0800000c3500000017d78400002f7b1000005cb2780000b6400000016a97400002b3fb000005656880000a3208000014400000002751b000004e2000000099c6000001312d0000025840000004a286000008e7130 3064)) (Nat.shiftLeft (Nat.lor 0x2b2b440000563c420000a6dad800014c5d7000028c82000005100000000a03f5600013a8d8000027100000004d3f64000099c6000001312d0000025c84300004b0800000094ea82000128a18000024d35c800048fb79000090c40800011ce260000234ce100004585da000088b000000111484000020d380000040df8800008000000000fe88800001f490880003e518500007b98a00000f424000001e600000003b9aca000073df160000e6a9000001cb91000003931e200007262000000e178100001be4400000379e4800006c93060000d841480001ab5390000342ab100006684000000c90f7000018b820000030d4000000614f4c0000bebc2000017bd8800002e593c00005b97440000b6400000016a97400002b54a20000567f600000acad10000158f10800029b6b6000053175c0000a3208000014400000002751b000004e200000009a7ec80001338c000002625a000004b90860000961000000128a180000243102000047389800008d33840001161768000222c0000004452100 (Nat.shiftLeft 0x6400000016a97400002bfb60800056e7508000ad5288000159fd800002b2b440000563c420000a6dad800014c5d7000028c8200000516e448000a2000000014224c200028122dc000501fab00009d46c00001388000000269fb200004ce300000098968000012e421800025840000004a817c800094ea82000128a18000024d35c800048fb7900009168e10001218810000239c4c00004699c200008ba0a10001161768000222c0000004452100000834e000001037e2000020000000003fa22000007d24220000f946140001ee62800003d090000007980000000f0cc620001dcd65000039ef8b00007354800000e5c8800001c9f4540003931e200007262000000e178100001be4400000379e4800006c93060000d841480001ab539000034f35180006855620000d0918e00019cea4400033420000006487b80000c5c100000188d7dc00030d4000000614f4c0000c11e7a00017d78400002f7b1000005cb2780000b72e8800016c80000002d52e8000057f6c10000ad5288000159fd80000 3072)) 6144)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x200000516e448000a2000000014224c200028122dc000501fab00009ed9f480013a8d80000271f35a0004e369540009c4000000135afb3000269fb200004ce300000099bda88001312d0000025c84300004b080000009502f9000129d504000252b3860004a28600000934d72000123ede4000245a384000486b6dc00090c40800011ce260000234ce1000045d05080008b0bb4000111600000022290800004418404000834e000001037e2000020000000003fa22000007d24220000f946140001ee62800003d090000007980000000f0cc620001e0be020003b9aca000073df160000e6a9000001cb9100000393e8a80007263c40000e4c4000001c2f02000037c88000006f3c900000daf26b0001b24c1800036105200006ad4e40000d3cd460001a68aa2000342ab100006848c70000ce752200019a10000003243dc00006386c58000c5c100000188d7dc00030d4000000614f4c0000c11e7a00017d78400002f7b1000005ddb198000baf48f000172c9e00002e395c40005b97440000b (Nat.shiftLeft 0x800121881000023c716900047389800008d3384000119914c800230ddad00045d05080008b0bb40001116000000222908000044184040008619244001069c000002096be300040df8800008000000000fe88800001f490880003e518500007b98a00000f44acd8001e848000003cc000000078cdc8c000f166188001e198c40003c17c040007735940000e7be2c0001cd5200000397220000072b9db4000e4fa2a0001c98f10000393100000070bc080000df22000001bcf24000036bc9ac0006d3627c000da1d518001b24c18000362a5420006c20a40000d5a9c80001a79a8c00034d15440006855620000d0918e00019cea4400033420000006487b80000c70d8b00018b8200000311afb800061a8000000c29e98000183c06100030479e80005f5e100000bdec400001776c660002ebd23c0005cb2780000b8e5710001704f610002dcba200005b20000000b54ba000015fdb040002b73a8400056a9440000acfec0000159df710002b2b440000563c420000a6dad800014c5d7000028c8 3072)) (Nat.shiftLeft (Nat.lor 0x36bc9ac0006d45842000da6c4f8001b43aa300036509250006c93060000d8a9508001b08290000356a72000069e6a30000d345510001a155880003424638000673a910000cd08000001921ee00003216b930006390962000c70d8b00018b8200000311afb800061a8000000c29e98000183c06100030479e80005f5e100000bdec400001776c660002ebd23c0005d21dba000b964f0000171cae20002e09ec20005b97440000b6400000016a97400002d428110005a23a06000b3773e40015fdb040002ba232500056e7508000ad5288000159fd800002b3bee20005656880000ac788400014db5b0000298bae0000521ae82000a32080000145b91200028800000005089308000a048b70001407eac00027b67d20004ea36000009c7cd6800138da5500027100000004d6becc0009a7ec8000133dfa380026718000004cded4400098968000012e421800025840000004aa51420009502f9000129d504000252b3860004a4a9820009450c00001269ae4000247dbc800048b470800090d6db (Nat.shiftLeft 0xa32080000145b91200028800000005089308000a048b70001407eac00027b67d20004ea36000009c7cd6800138da5500027100000004dad6810009ad7d9800134fd90000267bf470004ce300000099bda88001312d0000025c84300004b08000000954a2840012a05f2000253aa080004a5670c000949530400128a18000024d35c800048fb7900009168e1000121adb70002431020000478e2d20008eadfa20011ce260000234ce1000046645320008c3fa02001186ed680022e82840004585da000088b0000001114840000220c202000430c92200084435aa001069c0000020b2f78800412d7c600081bf100001036794c0020000000003fa22000007f3bc4e000fa48440001f28c280003dcc5000007a2566c000f424000001e600000003c66e4600078b30c4000f0cc620001e0be020003bd776500077abdc2000ee6b280001dc8ddd8003aa8eff0007421e32000e7be2c0001cd5200000397220000072b9db4000e4fa2a0001c98f10000393100000070bc080000df22000001bcf24000 3072)) 6144)) 12292)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x1d5477f8003a10f1900073eb721000e7be2c0001cd5200000397220000072b9db4000e4fa2a0001c98f10000393100000070bc080000dfef3c6001be4400000379e4800006e7d349000db5c742001b5e4d600036a2c210006d3627c000da1d518001b2849280036498300006c54a84000d841480001ad58f8400356a72000069e6a30000d345510001a659f2c003494c838006855620000d0918e00019cea4400033420000006487b80000c85ae4c0018e425880031c362c000633d5f1000c5c100000188d7dc00030e21d480061a8000000c29e98000183c06100030479e80005ffe6eb000bebc2000017bd8800002eed8cc0005d7a478000ba43b7400172c9e00002e395c40005c13d84000b7381a20016e5d100002d900000005aa5d00000b534ad20016a1924c002d428110005a23a06000b3773e40015fdb040002ba232500056e7508000ad5288000159fd800002b3bee20005656880000ac78840001582d91c002a8f282800546d981000a6dad800014c5d70000290d74100051cafe9 (Nat.shiftLeft 0x1cafe9000a32080000145e36de0028b72240005100000000a11261000140916e000280fd580004f6cfa40009d46c0000138f9ad000271b4aa0004e200000009b7e7c100136b5a040026b5f660004d3f64000099efd1c001338c00000266f6a20004c4b40000097210c00012dbf9ea0025840000004aa51420009502f9000129d504000252b3860004a4a9820009450c00001269ae4000247dbc800048b470800090d6db8001218c882002431020000478e2d20008eadfa20011ce260000234ce100004696c988008cc8a64001187f40400230ddad00046195dd8008ba0a10001161768000223653e400445800000088a420000110610100021cd5c2400434f38880086192440010886b540020d38000004165ef1000825af8c001037e20000206cf2980040000000007f44400000fe7789c001f490880003e80ed88007ca30a0000f731400001eca170c003d12b360007a12000000f300000001e337230003c598620007866310000f05f010001debbb28003bd5ee10007735940000ee46eec00 3072)) (Nat.shiftLeft (Nat.lor 0xa692001b6b8e840036bc9ac0006d5c377800da8b084001b4d89f000369221c4006d157dc800da1d518001b2849280036498300006c54a84000d841480001ad58f840035813dcc006ad4e40000d3cd460001a68aa200034cb3e58006929907000d0aac40001a1231c000339d4880006684000000cc6db61001921ee00003216b930006390962000c70d8b00018cf57c40031704000006235f70000c38875200186a00000030a7a600006146d7c800c1e0308001823cf40002fff3758005fa2e99800bf3e7a10017db34ea002faf0800005ef6200000bbb633000175e91e0002e90edd0005cb2780000b8e5710001704f610002dce0688005b97440000b6400000016a97400002d4d2b48005a86493000b50a044001688e818002cddcf90005971b86800b2b53310015ff59fa002bfb608000574464a000ae32d4b0015b9d420002b54a20000567f600000acefb88001595a200002b1e210000560b647000aa3ca0a00151b66040029b6b6000053662c8800a62eb80001486ba080028fa118c005 (Nat.shiftLeft 0x30000049a6b9000092a657d80123ede4000245a384000486b6dc00090c644100121881000023c71690004756fd10008e713000011a6708000234b64c40046645320008c6db28801187f40400230ddad00046195dd8008ba0a10001161768000225a84e600446ca7c80088b0000001114840000220c20200043f3c0ec0087c96dc8010e6ae120021ac75e200434f38880086192440010886b5400210304020041a700000082cbde200104b5f1800206fc4000040d9e53000811116a8010000000001fd11000003f9de270007d38cef800fa48440001f4076c4003e518500007c74bba800f817e01001ee62800003d942e18007ab07dd800f44acd8001e848000003cc000000078cdc8c000f166188001e198c40003c17c0400077aeeca000ef57b84001dcd6500003b91bbb0007555ffb800eaa3bfc001d1a94a2003a10f1900073eb721000e7be2c0001cd5200000397220000072b9db4000e4fa2a0001c98f10000393100000070bc080000dfef3c6001be4400000379e4800006ea7686800dcf 3072)) 6148)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xbdec40000178f1991002eed8cc0005d7a478000ba6e04480174876e8002e593c00005c72b88000b8bc8a480170c523b002e09ec20005b9c0d1000b72e8800016c80000002d52e800005a9a569000b50c9260016a14088002d11d0300059bb9f2000b2e370d001656a662002c803e620057fd67e800afed8200015e9f105002ba232500057196a5800ade12b18015b9d420002b54a20000567f600000acefb88001595a200002b1e210000560b647000aa3ca0a00151b66040029fe97420053f9b6a400a6dad800014d98b2200298bae00005242ab8c00a435d0400147d08c60028e57f48005190400000a2f1b6f00145b91200028800000005089308000a048b70001407eac00027b67d20004f30dd84009dbe58a8013a8d80000271f35a0004e369540009c4000000136fcf820026d6b408004d6becc0009a7ec8000133dfa380026718000004cded4400098968000012e421800025b7f3d4004b08000000954a2840012a67c71002540be40004a7541000094ace18001292a608002514 (Nat.shiftLeft 0x1e0be020003bff052e0077aeeca000ef57b84001dcd6500003b91bbb000758346c400eaabff7001d5477f8003a352944007421e32000e7d6e42001cf7c5800039aa40000072e4400000e573b68001c9f4540003939312e007263c40000e4c4000001c49f6df00385e0400006ff79e3000df22000001bd5131100379e4800006ea7686800dcfa692001b6b8e840036bc9ac0006d5c377800da8b084001b4d89f000369221c4006d157dc800da1d518001b28492800364a5986006c93060000d8a9508001b0829000035ab1f08006b027b9800d5a9c80001a9979190034f351800069a2a88000d32cf96001a592841003494c838006855620000d0918e00019cea4400033517dd6006684000000cc6db6100195a051b003243dc0000642d726000c7694128018eca3c10031c84b10006386c58000c67abe20018b8200000311afb800061d515c400c38875200186a00000030a7a600006146d7c800c23184280183c06100030479e80005ffe6eb000bf45d330017e7cf42002fb669d4005f5e100 3068)) (Nat.shiftLeft (Nat.lor 0x4b08000000954a2840012a67c71002540be40004a7541000094ace18001292a60800251430000049a6b9000092a657d80123ede4000247a90eb0048b470800090e64e940121b6a68802435b6e000486322080090c40800011ee8bcc8023c8cf5f00478e2d20008eadfa20011ce26000023744899004699c200008d2d93100119914c800231b6ca200461fd010008c376b400118657760022e82840004585da0000899d87c40112d427300223653e400445800000088a420000110610100021f9e0760043e4b6e40087357090010d63af10021a79c4400430c9220008607e64c010886b5400210304020041fe0dee00834e0000010597bc40020a987e100412d7c600081bf100001036794c00204445aa0040000000007f44400000fe7789c001f4e33be003e921100007d01db1000f946140001f1d2eea003e26264e007c0bf00800f7e6990801ee62800003d942e18007aee34a400f56f583801eac1f76003d1aa49a007a2566c000f424000001e600000003c66e4600078b30c4000f0cc620 (Nat.shiftLeft 0xbc78cc8801776c660002ebd23c0005d37022400ba43b7400172e1d70802e593c00005c72b88000b8bc8a480170c523b002e09ec20005c045e6200b7381a20016e5d100002d900000005aa5d00000b534ad20016a1924c002d428110005a23a06000b3773e400165c6e1a002cad4cc40059007cc400b0b74bc4015ff59fa002bfb60800057a7c41400ae88c940015c65a96002b784ac60056e7508000ad5288000159fd800002b3bee20005656880000ac78840001582d91c002a9ce10b00551e505000a8db302001509ade88029fe97420053f9b6a400a6dad800014d98b2200298bae00005242ab8c00a435d0400147d08c60028ed99530051cafe9000a32080000145e36de0028b72240005100000000a112610001410772c8028122dc000501fab0000a0316a04013db3e900027986ec2004edf2c54009d46c0000138f9ad000271b4aa0004e200000009b7e7c100136b5a040026b5f660004d3f64000099efd1c001338c00000266f6a20004c4b40000098615604012e421800025b7f3d40 3076)) 6148)) 12300)) 24596)) 49196)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x8f1000039310000007127db7c00e178100001bfde78c0037e71341006f91000000dea8988801bcf2400003753b434006e7d349000dbf983c401b6b8e840036bc9ac0006d5c377800da8b084001b4d89f000369221c4006d157dc800da1d518001b28492800364a5986006c93060000d8a9508001b0829000035ab1f08006b027b9800d5a9c80001ab1fe08803547667b006a65e46400d48b48f401a79a8c00034e63b410069c99f8200d345510001a659f2c0034b25082006929907000d0aac40001a1231c000341fdbd500673a910000ce1f1d64019a8beeb0033420000006636db0800cbdb42c401975c4958032b701e7006568146c00c95e113401921ee00003216b9300063b4a09400c7651e08018e425880031c362c000633d5f1000c612180c018b8200000311afb800061d515c400c38875200186a00000030a7a600006146d7c800c27c40840184630850030780c200060ccd0fe00c11e7a00017ff9bac002fd174cc005f9f3d0800bed9a750017d78400002f7b1000005e4be1920 (Nat.shiftLeft 0x5080008b0bb40001151acf6c0229450a08044cec3e200896a13980111b29f200222c0000004452100000885add3a0110610100021f9e0760043e4b6e40087357090010d63af10021a79c4400430c9220008607e64c010b63ba8402110d6a800420608040083fdd8320107f837b8020d38000004165ef100082a61f840104d1c0a402096be300040df88000081b3ca600102222d50020000000003ff90031007f44400000fe7789c001f7da47d803e9c677c007d24220000fa03b62001f28c280003e3a5dd4007c4c4c9c00f817e01001efcd321003dcc5000007b64015200f650b86001ebb8d29003d5bd60e007ab07dd800f4c4424401e8d524d003d12b360007a12000000f300000001e337230003c598620007866310000f05f010001dff8297003bd776500077abdc2000ee6b280001dc8ddd8003b64a62300764ec27e00eb068d8801d557fee003aa8eff0007501318200e8d4a51001d0878c80039f5b9080073df160000e6a9000001cb9100000395ceda000727d150000e4e4c4b801c9 3068)) (Nat.shiftLeft (Nat.lor 0x14d98b2200298bae000052b3630100a485571801486ba080028fa118c0051db32a600a395fd200146410000028bc6dbc00516f864900a2dc89000144000000028449840005079463300a083b9640140916e000280fd580005018b502009ed9f480013d4d7404027986ec2004edf2c54009d46c00001390e056c0271f35a0004e369540009c400000013723d524026df9f04004dad6810009ad7d9800134fd90000267d1e60804cf7e8e00099c6000001337b510002625a000004c30ab0200981c1ea2012e421800025b7f3d4004b08000000954a2840012a67c71002540be40004a7541000094ace18001292a60800251430000049a6b9000092a657d80123ede4000247a90eb0048e2eb71009184e72a0122d1c2000243993a500486da9a20090d6db8001218c88200243102000047ba2f32008f233d7c011e38b480023ab7e880047389800008dd12264011ab532cc0234ce100004696c988008cc8a6400118db65100230fe80800461bb5a0008c32bbb00117a5066c022e8b2308045d0 (Nat.shiftLeft 0x18031837fde8062fd14e500c5c100000188d7dc00030fe4bd18061d515c400c38875200186a00000030a7a60000614a04a100c28daf900184f881080308c610a0060f0184000c199a1fc01823cf40002fff3758005fa2e99800bf3e7a10017db34ea002faf0800005ef6200000bc97c3240178f1991002f0ab359805ddb198000baf48f000175e5b98402e9c9cba805d37022400ba43b7400172e1d70802e593c00005c72b88000b8bc8a480170f7ae4c02e1953bd805c3148ec00b827b080017011798802dd3fb73805b9c0d1000b72e8800016c80000002d52e800005a9a569000b50c9260016a14088002d11d0300059c5d97100b3773e400165c6e1a002cad4cc40059007cc400b0b74bc4015ff59fa002bfb60800057a7c41400ae88c940015c65a96002b784ac60056e7508000ad5288000159fd800002b3bee20005656880000ac7884000158bac54402b05b238005539c21600aa3ca0a0015377927402a36cc08005426b7a200a7fa5d08014fe6da90029d5aab380537f393300a6dad8 3072)) 6144)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x73eb721000e7be2c0001cd5200000397220000072b9db4000e4fa2a0001c9c9897003931e200007262000000e492010601c6e8e50403893edbe0070bc080000dfef3c6001bf389a08037c88000006f544c4400de79200001ba9da1a00373e9a48006dfcc1e200db5c742001b646d464036bc9ac0006d6fb2c100dab86ef001b51610800369b13e0006d24438800da2afb9001b43aa300036565d77806ca124a000d929661801b24c18000362a5420006c20a40000d72e8d9601ae296b9c035ad370e806b563e1000d604f73001ab53900003563fc11006a8eccf600d4cbc8c801a91691e8034f351800069cc768200d3933f0401a68aa200034cb3e58006964a10400d2891d2201a4a641c00342ab100006848c70000d07f6f54019cea440003387c7590066ab3fc100cd45f758019a1000000331b6d840065eda16200cbae24ac0195b80f38032b40a36006538323100c95e113401921ee00003242f65c80642d726000c7694128018eca3c10031c84b10006386c58000c67abe20018c2430 (Nat.shiftLeft 0x1160000002229080000442d6e9d0088308080010fcf03b0021f25b7200439ab8480086b1d788010d3ce220021864910004303f3260085b1dd420109febafa021225e34c04221ad5000842a70e10108182010020ff760c8041fe0dee0083bdc94501069c0000020b2f7880041530fc200828d67170104d1c0a402096be300040df88000081b3ca600102222d50020000000003ff90031007f5c3a2100fe88800001fcef138003efb48fb007d38cef800fa48440001f4076c4003e518500007c74bba800f898993801f02fc02003df9a642007b98a00000f7211fd201ed90054803d942e18007aee34a400f59197f201eadeb07003d583eec007aafdeb100f4c4424401e8d524d003d12b360007a12000000f300000001e57bca6403c66e4600078b30c4000f0cc620001e18b2c2c03c17c0400077fe0a5c00ef5dd94001deaf708003b9aca00007723776000ed92988c01d93b09f803b125f088075db9c9700eb068d8801d557fee003aa8eff0007501318200e9123b6201d1a94a2003a10f1900 3072)) (Nat.shiftLeft (Nat.lor 0xf962a004ea36000009c8702b60138f9ad000271b4aa0004e200000009b91ea920136fcf820026d6b408004d6becc0009a97560b0134fd90000267d1e60804cf7e8e00099c6000001337b51000265965c8c04c76f0648098e47213013185370202625a000004c30ab0200982505b50130383d44025c84300004b6fe7a80096100000012bfb19e6025528a10004a99f1c4009502f9000129d504000252b3860004a4a982000948d92090128a18000024d9a5204049a6b9000092a657d80123ede4000247a90eb0048e2eb71009184e72a0122d1c2000244cce5f404873274a0090db53440121adb7000243191040048620400008f745e64011e467af8023c71690004756fd10008e713000011c5df3a20237448990046b8e92d808d5a9966011a6708000234b64c40046645320008c8b6d2b0118db65100230fe80800461bb5a0008c32bbb00117a5066c022e8b2308045d05080008b0bb40001151acf6c0229450a080451c4527808a068d9301133b0f880225a84e600448d92788088d94f9001 (Nat.shiftLeft 0x2a77b00b86291d801704f610002e022f31005bb413c780b74fedce016e70344002dcba200005b20000000b5c843b1016a97400002d4d2b48005a8ff11c80b50c9260016a14088002d11d0300059e804d480b38bb2e20166ee7c8002cb8dc3400595a998800b22df269016401f31002c5d88ef40585ba5e200affacfd0015fdb040002beb0a484057c0e52180af4f8828015d11928002b8cb52c0056f0958c00adcea100015aa5100002b3fb000005677dc4000acad10000158f1080002b1758a880560b647000ac04e9b50154e7085802a8f28280054dde49d00a9b7d1e10151b6604002a135bd10053fd2e8400a7f36d48014ead559c029bf9c9980536d6c0000a6cc5910014c5d700002959b18080527d916980a485571801486ba080028faa3fc4051f4231800a3b6654c01472bfa40028c82000005178db7800a2df0c920145b912000288000000050ab1fce80a11261000141e518cc02820ee590050245b8000a03f5600014062d408027b67d20004f535d01009e61bb08013c876da20276 3072)) 6148)) 12296)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0xf0401a68aa200034cb3e58006964a10400d2891d2201a4a641c00346ef134406855620000d0918e0001a0fedea8033f506e440673a910000ce1f1d64019aacff04033517dd6006684000000cc6db6100197b68588032eb892b00659930d880caf183670195b80f38032b40a36006538323100c95e1134019224138203243dc00006485ecb900c88acbe30190b5c980032120b084063b4a09400c7651e08018e425880031c362c000633d5f1000c612180c018c1bfef40317e8a728062e0800000c46bee000187f25e8c030ea8ae20061cea83d80c38875200186a00000030b4e15dc0614f4c0000c294094201851b5f200309f102100613d412080c23184280183c0610003066687f00608f3d0000bffcdd60017e8ba66002fcf9e84005f6cd3a800bebc2000017bd8800002f3c76bc405e4be19200bc78cc880178559acc02f033444405ddb198000baf48f000175e5b98402e9c9cba805d37022400ba43b7400172e1d70802e593c00005c8b00fd80b8e57100017179149002e1ef5c9805c3 (Nat.shiftLeft 0xc03c17c0400077fe0a5c00efc5c00701debbb28003bd5ee10007735940000ee46eec001db25311803b27613f00764a073880ec497c2201d77b67da03aedce4b80758346c400eac8fd8301d557fee003aa8eff0007501318200e9123b6201d1a94a2003a10f1900073eb721000e7be2c0001cddd6c86039aa40000072e4400000e573b68001ca415ac20393e8a80007272625c00e4c7880001c988000003924804180721516f980e374728201c645d59203893edbe0070bc080000dfef3c6001bf389a08037c88000006f544c4400de79200001bbb56b4203753b434006e7d349000dce51eb501b7f30788036d71d08006d91b51900daf26b0001b5becb04036ae1bbc006d45842000da6c4f8001b4910e200368abee4006d0ea8c000d95975de01b28492800364a5986006c93060000d8a9508001b0829000035cba365806b8a5ae700d6c16d3101ad69b874035ab1f08006b027b9800d5a9c80001ab1fe08803547667b006a65e46400d48b48f401a80fcc32034f351800069cc768200d3933 3072)) (Nat.shiftLeft (Nat.lor 0x897bf25a8112d4273002246c93c40448ac252c088d94f90011160000002229080000442d6e9d0088308080010fcf03b0021f25b7200439ab8480086b1d788010d3ce22002186cd8a20430c9220008607e64c010b63ba840213fd75f404244bc698084435aa00108780ec50210a9c3840420608040083fdd8320107f837b8020ef72514041a700000082cbde2001054c3f08020a359c5c04134702900825af8c001049f4b2902080c0802040df88000081b3ca6001028c13f30204445aa0040000000007ff2006200feb8744201fd335bae03fa22000007f3bc4e000fd93098301fb0f111203f017f00407df691f600fa7dab9901f4e33be003e921100007d01db1000f946140001f1d2eea003e26264e007c0bf00800f7e6990801ee62800003dc847f4807b64015200f650b86001ebb8d29003d6465fc807ab7ac1c00f560fbb001eabf7ac403d311091007a35493400f44e92db01e8959b0003d0d6514407a12000000f300000001e57bca6403c66e4600078b30c4000f0cc620001e18b2c2 (Nat.shiftLeft 0x33e8f3040267bf470004ce300000099bda8800132cb2e460263b7832404c7239098098c29b8101312d0000026185581004c1282da80981c1ea2012ef2c6f5025dd60a6204b9086000096dfcf50012d91c62b025840000004afec67980954a2840012a67c71002540be40004a7541000094ace18001292a6080025236482404a453fcdc0947b9f578128a18000024d9a5204049a6b9000092fae3748125f17da1024a995f60048fb79000091ef06f18123d487580247175b88048c27395009168e10001226672fa0243993a500486da9a20090d6db8001218c88200243102000047ba2f32008f233d7c011e38b480023ab7e8800474ad958408e713000011c5df3a20237448990046c835ac408d71d25b011ab532cc0234ce100004696c988008d201a0c8119914c8002322db4ac04636d944008c3fa02001186ed6800230caeec0046159e61c08bd5d62f8117a5066c022f06c08a045d16461008ba0a1000116176800022a359ed804528a141008a4bfb38811471149e02281a364c044cec3e200 3072)) 6144)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xd35762057a7c41400aecdac89815d16f5e502ba232500057196a5800ade12b18015b9d420002b54a20000567f600000acefb8800159cb264502b2b440000563c420000ac5d62a201582d91c002b013a6d4055b6c06240aa73842c0154e3291102a8f28280054dde49d00a9b7d1e10151b6604002a135bd10053fd2e8400a7f36d48014eca7d65029d5aab380537f393300a6dad800014d98b2200299abf872053175c0000a58a0520814acd8c040293f538fa0527d916980a485571801486ba08002909e3086051f547f880a3e8463001476cca98028e57f48005190400000a30318668145e36de0028b7c32480516e448000a2022866814400000002858ba8c2050ab1fce80a112610001420f4a570283ca31980505ee07040a083b9640140916e000280fd580005018b502009ed9f480013d4d7404027986ec2004f21db68809dbe58a8013a8d800002721c0ad804e3e6b40009c6d2a800138800000027031872204dc8f549009b7e7c100136b5a040026b5f660004d4bab05809a7ec80001 (Nat.shiftLeft 0x97a300c3aa2b8801875186c7030e7541ec061c43a9000c35000000185a70aee030a7a60000614a04a100c28daf900184f881080309ea09040613b329b40c23184280183c0610003066687f00608f3d0000bffcdd60017e8ba66002fcf9e84005f9469fc40bed9a750017d78400002f7b1000005e78ed7880bc97c3240178f1991002f190b0d205e1566b300bc0cd11101776c660002ebd23c0005d796e6100ba7272ea0174dc089002e90edd0005cfcefeac0b9d00cf08172e1d70802e593c00005c8b00fd80b8e57100017179149002e1ef5c9805c32a77b00b86291d801705a63eb02e09ec20005c045e6200b807ce09816ed04f1e02dd3fb73805b9c0d1000b72e8800016c80000002d79883d205ae421d880b54ba000016a695a4002d47f88e405a86493000b50a0440016928612102d11d0300059e804d480b38bb2e20166ee7c8002cb8dc3400595a998800b22df269016401f31002c6021aa2058bb11de80b12d9e3181616e978802bfeb3f40057f6c10000afac2921015f03948602bd 3072)) (Nat.shiftLeft (Nat.lor 0x58201b570dde0036a2c210006d3627c000da48871001b455f720036875460006ce66b1dc0d95975de01b28492800364a5986006c93060000d8a9508001b0829000035dd2ed2a06b9746cb00d714b5ce01ad82da62035ad370e806b563e1000d604f73001ab6ad1d10356a7200006ac7f82200d51d99ec01a997919003522d23d006a155dc440d407e61901a79a8c00034e63b410069c99f8200d345510001a659f2c0034b250820069448e9100d25320e001a37789a20342ab100006848c70000d07f6f54019fc99c81033f506e44067aa67bb40cf09d45c819cea440003387c7590066d45bb4c0cd567f82019a8beeb0033420000006636db0800cbdb42c401975c4958032cc986c406578c1b380cadc079c0195a051b00329c191880651964e040c95e1134019224138203243dc00006485ecb900c88acbe30190b5c980032120b084063b4a09400c7651e08018e425880031c362c00063671a9e40c67abe20018c243018031837fde8062fd14e500c5c1000001893dded10311afb800061fc (Nat.shiftLeft 0x29003d6465fc807ab7ac1c00f560fbb001eabf7ac403d311091007a51198440f46a926801e89d25b603d12b360007a1aca2880f424000001e600000003cbf020b60795ef29900f19b918001e2cc310003c331880007862cb0b00f05f010001dff8297003bf17001c077aeeca000ef57b84001dcd6500003b91bbb00077191dac40ed92988c01d93b09f803b25039c407624be1100ebbdb3ed01d76e725c03ac1a3620075647ec180eaabff7001d5477f8003a8098c10074891db100e8d4a51001d0878c80039f8c0442073eb721000e7be2c0001cddd6c86039aa400000734d6677c0e5c8800001cae76d0003955aac7207291f4a0c0e520ad6101c9f4540003939312e007263c40000e4c4000001c924020c0390de223e0721516f980e374728201c645d59203893edbe0070da0a3840e178100001bfde78c0037e71341006f91000000ded45b0d81bd5131100379e4800006eed5ad080dd4ed0d001b9f4d2400373947ad406dfcc1e200dba5067881b6b8e840036c8da8c806d79358000dadf6 3076)) 6148)) 12296)) 24596)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x408a388a4f01140d1b260226761f10044bdf92d40896a139801123649e202245612960447b112fa088d94f90011160000002229080000442d6e9d0088308080010fcf03b0021f649a31043ebf4d56087c96dc8010e6ae120021ac75e200434f388800861b3628810c32488002181f9930042d8eea10085a275cec10a31359b8213fd75f404244bc6980845d79a4410886b5400210f01d8a04215387080840c10080107fbb064020ff06f70041dee4a28083a157b241072b646a820d38000004165ef100082a61f8401051ace2e0209a381480412d7c6000824fa59481040604010206fc4000040d9e53000814609f98102222d500203cc3ac1040000000007ff61a7840ffe400c401fd70e88403fa66b75c07f49dd68c0fe88800001fcef138003f64c260c07ec3c44480fc05fc0101f7da47d803eccd628207d3ed5cc80fa719df001f490880003e80ed88007ca30a0000f8e9775001f131327003e05f804007bf34c8400f778b43c81ee62800003dc847f4807b64015200f650b86001ebb8d (Nat.shiftLeft 0x130c2ac0802609416d404c0e0f510097b6af3f412ef2c6f5025dd60a6204b9086000096dfcf50012d91c62b0259e3d95104b340c752096100000012bfb19e6025528a10004a99f1c4009502f9000129d504000252b3860004a4a982000948d9209012914ff370251ee7d5e04a286000009366948101269ae400024beb8dd20497c5f684092b5fc5c41254cafb00249af55d10490f520ca091f6f2000123de0de30247a90eb0048e2eb71009184e72a0122d1c2000244cce5f404873274a0090db53440121adb7000243191040048620400008f745e64011e467af8023c7169000478296cc208eadfa20011d2b65610239c4c000047177ce8808dd12264011b6ac869823641ad62046b8e92d808d5a9966011a6708000234b64c40046900d06408d099cccc119914c8002322db4ac04636d944008c3fa02001186ed6800230caeec0046159e61c08bd676864117abac5f022f4a0cd8045e0d811408ba2c8c20117414200022d993ca104585da00008ad0817c41151acf6c0229450a0804525fd9c 3072)) (Nat.shiftLeft (Nat.lor 0x6df47840546d981000a84d6f44014ff4ba10029fcdb520053b29f5940a756aace014dfce4cc029b6b6000053662c8800a66afe1c814c7e69b88298bae000052d5eb83e0a58a0520814acd8c040293f538fa0527d916980a4ad3b9641490aae300290d7410005213c610c0a3ea8ff10147d08c60028ed99530051cafe9000a320800001460630cd028bc6dbc00516f864900a2dc890001446273a8828808a19a05100000000a162ea308142ac7f3a028449840005083d295c0a0f28c6601417b81c102827dc5e105041dcb200a048b70001407eac000280c5a81004f99a454a09f05ec92c13db3e900027a9ae80804f30dd84009e43b6d1013c6cb280827813d1ad04edf2c54009d4cd39cc13a8d8000027273681504e43815b009c7cd6800138da5500027100000004e0630e4409bdf14acc13723d524026df9f04004dad6810009ad7d98001352eac160269fb200004d272b602099f479820133dfa380026718000004cded44000996597230131dbc192026391c84c04c614dc080989680000 (Nat.shiftLeft 0x875c200b964f00001722c03f602e395c40005c5e452400b87bd7260170ca9dec02e18a476005c1698fac0b827b080017011798802e01f382605bb413c780b74fedce016e75dc4882dce0688005b97440000b6400000016bcc41e902d7210ec405abe84a260b54ba000016a695a4002d47f88e405a86493000b50a0440016928612102d11d0300059e804d480b3abaf91c1671765c402cddcf90005971b86800b2de260c41656a662002cab6b88105916f93480b200f9880163010d5102c5d88ef4058b81ac560b12d9e31816244afab82c3391bc70585ba5e200affacfd0015fdb040002beb0a484057c0e52180af74d5d8815e9f105002bb36b2260574ab6d420ae8b7af2815d11928002b8cb52c0056f0958c00adcea100015aa5100002b4cc22c90567f600000acefb8800159cb264502b2fb2f870565895a320acad10000158f1080002b1758a880560b647000ac04e9b50157b1041182adb603120558fd13b20aa73842c0154e3291102a9821c610552d180b60aa3ca0a0015377927402a 3072)) 6148)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x6100197b68588032eb892b00659930d880caf183670195b80f38032b40a36006538323100ca32c9c08192f71c5883257844d00648904e080c90f7000019217b2e403222b2f8c0643803bb60c85ae4c00190905842031da504a0063b28f0400c7212c40018e1b1600031b38d4f20633d5f1000c612180c018c1bfef40317e8a728062e0800000c4cc150441893dded10311afb800061fc97a300c3aa2b8801875186c7030e7541ec061c43a9000c35000000185a70aee030a7a60000614a04a100c28daf900184f881080309ea09040613b329b40c23184280183d21dec830780c200060ccd0fe00c11e7a000180634da082fff3758005fdf7e75e0bf45d330017e7cf42002fca34fe205f8331eba0bef34261417db34ea002faf0800005f17239120bdec4000017a08fa0182f3c76bc405e4be19200bc78cc880178c8586902f0ab359805e06688880bbde40b2c1776c660002eeb010c105dbe7817e0baf48f000175e5b98402e9c9cba805d37022400ba43b7400173f3bfab02e74033c205cb (Nat.shiftLeft 0x8037c88000006f6a2d86c0decfbf6941bd72de06837aa2622006f3c900000dddab5a101ba9da1a003744383d106e7d349000dce51eb501b8f0aa5d836fe60f1006dd2833c40db5c742001b646d464036bc9ac0006d73453520dadf658201b570dde0036a2c210006d3627c000da48871001b455f720036875460006ce66b1dc0d95975de01b28492800364a5986006c93060000d8a9508001b082900003602aeaf106bba5da540d72e8d9601ae296b9c035c18908906b60b69880d6b4dc3a01ad58f840035813dcc006adab47440d5a9c80001ab1fe08803547667b006a65e46400d48b48f401a855771103501f9864069e6a30000d3b02712c1a731da08034e4cfc10069a2a88000d32cf96001a6354170834b250820069448e9100d25320e001a381828e8346ef13440687f8d1f60d0aac40001a1231c000341fdbd50067f2672040cfd41b91019ee3f1a9833d533dda06784ea2e40ce752200019c80a4108338e7ae1f0670f8eb200cda8b769819aacff04033517dd6006684000000cc6db 3072)) (Nat.shiftLeft (Nat.lor 0x7aafdeb100f4c4424401e944661103d212926707a35493400f44e92db01e8959b0003d0d6514407a12000000f300000001e5f8105b03caf794c80790a2fa460f20b127c41e337230003c62ddf05078b30c4000f0cc620001e18b2c2c03c17c0400077fe0a5c00efc5c00701debbb28003bd5ee10007735940000ee46eec001dc6476b103b64a623007655159a20ec9d84fc01d9281ce203b125f088075ded9f680ebb7392e01d60d1b1003ab23f60c07555ffb800eaa3bfc001d404c60803a448ed880746a528800e843c64001cfc60221039f5b9080073df160000e760576041ce948b13839bbad90c07354800000e69accef81cc8e10cb8397220000072b9db4000e556ab1c81ca8bb11e83948fa5060729056b080e4fa2a0001c9c9897003931e200007262000000e492010601c8eee8d08390de223e0721516f980e374728201c674a93a838cd854df0719821f260e322eac901c4cfb58e83893edbe007116aa5020e1b4147081c2f02000038331cbd1070620609a0dfef3c6001bf389a (Nat.shiftLeft 0x610e6ae120021ca5d02084358ebc400869e7110010c71c87d42186cd8a20430c9220008607e64c010b63ba84021689d73b042a84dc2f0852064fe610a31359b8213fd75f404244bc6980845d79a4410886b5400210f55d888421e03b140842a70e10108182010020ff760c8041fe0dee0083bdc945010742af64820e56c8d5041a7000000831a4167210597bc40020a987e1004146b38b808268e0520104b5f18002093e96520410181004081bf100001036794c0020575b4d8840a304fcc0811116a80101e61d60820248824d84042c395508000000000ffec34f081ffc8018803fae1d10807f4cd6eb80fe93bad181fd11000003f9de270007ec984c180fd87888901fa264d9083f017f00407df691f600fb3358a081f62fbc1783e9f6ae6407d38cef800fa48440001f4076c4003e518500007c74bba800f898993801f09e0f6183e05f804007bf34c8400f7834ff841eef1687903dcc5000007b908fe900f6c802a401eca170c003d8ed48c907aee34a400f59197f201eadeb07003d583eec 3076)) 6148)) 12296)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x4ad7f171049532bec00926bd57441243d48328247dbc800048f78378c091ea43ac01238badc40246139ca8048b47080009133397d0121cc9d2802436d4d100486b6dc00090c6441001218810000240e14398847ba2f32008f233d7c011e38b480023c14b66104756fd10008e95b2b0811ce260000238bbe744046e89132008db56434c11b20d6b10235c7496c046ad4cb3008d338400011a5b26200234addea5846936719108d201a0c811a133999823322990004645b695808c6db28801187f40400230ddad00046195dd8008c2b3cc3811817c047422f59da19045eaeb17c08bd283360117836045022e8b2308045d05080008b664f284116176800022b4205f104546b3db008a68b633e114a2850402292fece20451c4527808a21e57821141e666242281a364c04502ed4390899d87c40112f7e4b50225a84e60044a2d4c310891b24f101122b094b0223d8897d0446ca7c80088b00000011148400002216b74e80441840400087e781d8010fb24d18821f5fa6ab043e4b6e400876f246c (Nat.shiftLeft 0x1fab0000a0316a04013e669152827c80329984f82f649609ed9f480013d4d74040279ef97c784f30dd84009e43b6d1013c6cb280827813d1ad04edf2c54009d83bd80a13a99a73982751b000004e7f8de5109c9cda0541390e056c0271f35a0004e369540009c600eb96138800000027031872204def8a56609b91ea920136ff3731c26df9f04004dad6810009b475f456135c468a0426b5f660004d4bab05809a7ec80001349cad808268fa263c84cfa3cc10099efd1c001338c00000266f6a20004cdce94710996597230131dbc192026391c84c04c614dc080989680000130c2ac0802609416d404c0e0f510097b6af3f412ef2c6f5025dd60a6204b9086000096dfcf50012d91c62b025a06bfb084b3c7b2a20966818ea412c2000000257f633cc04aedcc0230954a2840012a67c71002546a9fb584a817c800094ea8200012959c300025254c10004a46c90480948a7f9b812901af49c251ee7d5e04a286000009377338e6126cd2902024d5a41d0849a6b9000092fae3748125f17da102 3072)) (Nat.shiftLeft (Nat.lor 0xea100015aa5100002b4cc22c90567f600000acefb8800159cb264502b2fb2f870565895a320acad10000158f1080002b1758a880560b647000ac04e9b501580200aac2af6bbbc4855ec410460ab6d80c48156534cd742ac7e89d90554d470710aa7914c82154e7085802a9c6522205530438c20aa5a3016c15479414002a6ef24e8054dbe8f080a8db302001509ade88029fe97420053f9b6a400a7653eb2814ead559c029c7d11288537f393300a6dad800014d98b2200299abf8720531f9a6e20a62eb800014b57ae0f8296281482052b3630100a54b093b214a4653ea4293f538fa0527d916980a4ad3b9641490aae300290d7410005213c610c0a3ea8ff10147d08c60028ed99530051d8d86010a395fd200146b34159428c820000051818c3340a2f1b6f00145c71df3428b7c32480516e448000a23139d441440450cd0288000000050cbc63bf0a162ea308142ac7f3a028449840005083d295c0a0f28c6601417b81c102827dc5e105041dcb200a051af402140916e000281203ab9850 (Nat.shiftLeft 0x816582eed8cc0005dd6021820bb7cf02fc175e91e0002ebcb730805d39397500ba6e04480174876e8002e7e77f5605ce8067840b99a872d6172e1d70802e593c00005c8b00fd80b913adb22171cae20002e2f2292005c3deb9300b8654ef60170c523b002e0b4c7d605c13d84000b808bcc401700f9c1302dedbba1285bb413c780b74fedce016e75dc4882dce0688005b97440000b6400000016c7a0c4442d79883d205ae421d880b57d0944c16ac03acc42d52e800005a9a569000b51fe239016a1924c002d428110005a4a184840b44740c00167a0135202ceaebe47059c5d97100b3773e400165c6e1a002cb7898310595a998800b2adae2041645be4d202c803e620058e60abd70b1bad5f42163010d5102c5d88ef4058b81ac560b12d9e31816244afab82c3391bc70585ba5e200affacfd0015fdb040002beb0a484057c0e52180af74d5d8815e9f105002bcfc9a7385766d644c0aeb21c2b215d2adb5082ba2debca0574464a000ae32d4b0015c4764d842b7a90331856f0958c00adc 3076)) 6148)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x10065e2dce930cbc3de8021975c4958032cc986c406578c1b380cadc079c0195a051b00329c191880651964e040c97b8e2c4192bc2268032448270406487b80000c90bd97201911597c60321cec2d88643803bb60c85ae4c00190905842031e93a0d2863b4a09400c7651e08018e425880031c362c00063671a9e40c67abe20018c243018031837fde8062fd14e500c5c10000018ae40716c3133054110624f77b440c48587e22188d7dc00030fe4bd18061d515c400c3a8c36381873aa0f6030e21d480061a8000000c2d3857701853d3000030a50250806146d7c800c27c40840184f504820309d994da06118c21400c1e90ef64183c0610003066687f00609fdb0d90c11e7a0001814c7b104300c69b4105ffe6eb000bfbefcebc17e8ba66002fcf9e84005f9469fc40bf0663d7417de684c282fbbb307485f6cd3a800bebc2000017c5c8e4482f7b1000005e823e8060bcf1daf10179ab57f042f25f0c9005e3c664400bc6682786178c8586902f0ab359805e06688880bbe93f8ae177bc (Nat.shiftLeft 0xf0db236a3201b6261efa436bc9ac0006d73453520dadf658201b570dde0036a2c210006d3627c000da48871001b45cb35e4368abee4006d0ea8c000d9ccd63b81b2b2ebbc036509250006c94b30c00d9260c0001b187fa344362a5420006c20a40000d81ef7eb21b0157578835dd2ed2a06b9746cb00d714b5ce01ae0c4844835b05b4c406b5a6e1d00d6ac7c2001ac09ee600356d5a3a206ad4e40000d58ff04401aa3b33d8035437e6aa86a65e46400d498ddbe21a9202c9e43522d23d006a155dc440d407e61901a79a8c00034ec09c4b069cc768200d3933f0401a71cd666434d154400069967cb000d31aa0b841a5928410034a24748806929907000d1c1b1c961a381828e8346ef13440687f8d1f60d0aac40001a1231c000341fdbd500683e9abe10d038c23a619fc99c81033f506e44067b8fc6a60cf54cf76819e13a8b90339d4880006720290420ce3ca1ce219c73d70f83387c7590066d45bb4c0cd567f82019a8beeb003342000000667e12cdf0cc70dde42198db6c20032f6d0b 3072)) (Nat.shiftLeft (Nat.lor 0x1d9281ce203b125f088075f99eb590ebbdb3ed01d76e725c03ac1a3620075647ec180eaaf9ec6e1d557fee003aa8eff0007507146f10ea02630401d39d3e0643a5730255874891db100e8d4a51001d0878c80039f8c0442073eb721000e7be2c0001cec0aec0839d291627073862af9d0e6eeb64301cd520000039a6b33be073238432e0e5c8800001cb4751f44395ceda00072ab558e40e545d88f41ca47d283039482b5840727d150000e4e4c4b801c98f1000039310000007249008300e477746841c86f111f0390a8b7cc071ba394100e35fa931a1c674a93a838cd854df0719821f260e322eac901c4cfb58e83893edbe007116aa5020e1b4147081c3384abec385e04000070a49de810e0cc72f441c1881826837fbcf18006fce268200df22000001bda8b61b037b3efda506f5cb781a0dea8988801bcf24000037782a14a86eed5ad080ddd69777e1ba9da1a003744383d106e7f5d1810dcfa692001b9ca3d6a0371e154bb06e087d4530dbf983c401b74a0cf1036d71d08006d96fb12 (Nat.shiftLeft 0x3ffb0d3c207ff2006200ff90caa461ff0e904443fae1d10807f4cd6eb80fe93bad181fd11000003f9de270007ec984c180fd87888901fa264d9083f184d9da87e2dfd0110fc05fc0101f7da47d803eccd628207d8bef05e0fa7dab9901f4e33be003e921100007d01db1000f946140001f1d2eea003e26264e007c40e145d0f84f07b0c1f02fc02003df9a642007bd7d1cb10f7a35f1821ef069ff083dde2d0f207b98a00000f7211fd201ed90054803d942e18007b1da91920f627b04fe1ebb8d29003d71aad0a87ac8cbf900f56f583801eac1f76003d57ef58807aa5d52b10f4c4424401e944661103d24bd0f187a42524ce0f46a926801e89d25b603d12b360007a1aca2880f424000001e627fd0843cc0000000797e0416c0f2bde53201e428be9183c82c49f1078cdc8c000f18b77c141e2cc310003c331880007862cb0b00f05f010001dff8297003bf17001c077aeeca000ef57b84001dd11c5b843b9aca00007723776000ee323b5881db25311803b546178187655159a20ec9d84fc0 3076)) 6148)) 12300)) 24600)) 49196)) 98396))

def tab : Table where
  odd := 1179
  all := 5046
  row i := (data.shiftRight (i.mul 39)).mod 549755813888

end Ref939.Roots

namespace Ref939.Roots

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem covered : cover 39 tab.accept := by decide +kernel

end Ref939.Roots
