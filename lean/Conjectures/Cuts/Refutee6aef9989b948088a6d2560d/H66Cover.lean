import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace Ref939.High

/- Direct recursors are used for kernel computation. -/
def rangeOne (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true fun i prev => f i.succ && prev

theorem rangeOne_ok {n i : ℕ} {f : ℕ → Bool} (yes : rangeOne f n)
    (lo : 0 < i) (hi : i ≤ n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f (n+1) && rangeOne f n) = true at yes
    rw [Bool.and_eq_true] at yes
    rcases hi.eq_or_lt with he | he
    · rw [he,yes.1]
    · exact ih yes.2 (by omega)

def rootAt (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun i => i)
    (fun b next i =>
      let j := i.add (Nat.shiftLeft 1 b)
      next (bif (j.pow 4).ble n then j else i))

theorem rootAt_ok {r lo b : ℕ} (l : lo ≤ r) (h : r < lo + 2^b) :
    rootAt (r^4) b lo = r := by
  induction b generalizing lo with
  | zero => change lo = r; simp at h; omega
  | succ b ih =>
    rw [pow_succ] at h
    let j := lo + 2^b
    change rootAt (r^4) b
      (bif Nat.ble ((lo + (1 <<< b))^4) (r^4) then lo + (1 <<< b) else lo) = r
    rw [Nat.shiftLeft_eq,one_mul]
    rcases le_or_gt j r with hl|hl
    · have he := Nat.ble_eq.mpr (Nat.pow_le_pow_left hl 4)
      unfold j at he hl
      rw [he]
      exact ih (lo:=lo+2^b) hl (by omega)
    · have hh := Nat.pow_lt_pow_left hl (by decide : 4 ≠ 0)
      have he : Nat.ble (j^4) (r^4) = false :=
        Bool.eq_false_iff.mpr fun hx => hh.not_ge (Nat.ble_eq.mp hx)
      unfold j at he hl
      rw [he]
      exact ih l hl

def cap : ℕ := 2^74
def top : ℕ := 370727

theorem cap_top : cap ≤ (top+1)^4 := by decide +kernel

theorem fourth_le {a n r : ℕ} (_hn : 0 < n)
    (lt : n*r^4 < cap) (hi : cap ≤ n*(a+1)^4) : r ≤ a := by
  by_contra! h
  exact lt.not_ge (hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))

theorem under_top {n r : ℕ} (hn : 0 < n) (lt : n*r^4 < cap) : r ≤ top :=
  fourth_le hn lt (cap_top.trans (Nat.le_mul_of_pos_left _ hn))

/-- Reject a reconstructed pair t,k by an exact integer fourth-root check. -/
def reject (D E t k : ℕ) : Bool :=
  let c := t.pow 4
  let y := E.mul (k.pow 4)
  cap.ble c || c.ble y ||
    let x := c.sub y
    !(x.mod D).beq 0 ||
      let n := x.div D
      !(n.mod 16).ble 1 || !(n.mod 5).ble 1 ||
        !((rootAt n 19 0).pow 4).beq n

theorem mod16_pow (r : ℕ) : r^4 % 16 ≤ 1 := by
  rw [Nat.pow_mod]
  have h : ∀ v : Fin 16, v.val^4 % 16 ≤ 1 := by decide +kernel
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

theorem mod5_pow (r : ℕ) : r^4 % 5 ≤ 1 := by
  rw [Nat.pow_mod]
  have h : ∀ v : Fin 5, v.val^4 % 5 ≤ 1 := by decide +kernel
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

theorem reject_ok {D E t k r : ℕ} (hD : 0 < D) (hr : 0 < r)
    (lt : t^4 < cap) (eq : D*r^4 + E*k^4 = t^4) (h : reject D E t k) : False := by
  have hx : D*r^4 < cap := lt_of_le_of_lt (by omega) lt
  have hy : E*k^4 < t^4 := by rw [← eq]; exact Nat.lt_add_of_pos_left (by positivity)
  have hw : r < 0+2^19 := (under_top hD hx).trans_lt (by decide)
  have hh := rootAt_ok (by omega : 0 ≤ r) hw
  change (Nat.ble cap (t^4) || Nat.ble (t^4) (E*k^4) ||
    (!(Nat.beq ((t^4 - E*k^4) % D) 0) ||
      let n := (t^4 - E*k^4) / D
      !(Nat.ble (n % 16) 1) || !(Nat.ble (n % 5) 1) ||
        !(Nat.beq ((rootAt n 19 0)^4) n))) = true at h
  have he : t^4-E*k^4 = D*r^4 := by omega
  rw [he,Nat.mul_div_cancel_left _ hD,Nat.mul_mod_right] at h
  simp [Nat.ble_eq.mpr (mod16_pow r),Nat.ble_eq.mpr (mod5_pow r),
    Nat.ble_eq,lt.not_ge,hy.not_ge,hh] at h

/-- The two rows (a,-b),(c,d) have determinant m. -/
structure Grid where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Grid
variable (g : Grid)

def good (m u : ℕ) : Bool :=
  ((g.a.mul g.d).add (g.b.mul g.c)).beq m &&
  ((g.a.mul u).mod m).beq (g.b.mod m) &&
  (((g.c.mul u).add g.d).mod m).beq 0

def offset (m S : ℕ) : ℕ := ((g.b.mul S).div m).succ
def height (m S : ℕ) : ℕ := ((g.a.mul top).div m).add (g.offset m S)
def width (m S : ℕ) : ℕ := ((g.c.mul top).add (g.d.mul S)).div m

def check (D E m u S : ℕ) : Bool :=
  g.good m u &&
  rangeOne (fun i => rangeOne (fun j =>
    let t := ((g.d.mul i).add (g.b.mul j)).sub (g.d.mul (g.offset m S))
    let k := ((g.a.mul j).add (g.c.mul (g.offset m S))).sub (g.c.mul i)
    reject D E t k) (g.width m S)) (g.height m S)

variable {m u S t k i j : ℕ}

theorem recover (hm : 0 < m) (det : g.a*g.d+g.b*g.c=m)
    (hi : g.a*t+m*g.offset m S = g.b*k+m*i)
    (hj : g.c*t+g.d*k = m*j) :
    g.d*i+g.b*j-g.d*g.offset m S = t ∧
      g.a*j+g.c*g.offset m S-g.c*i = k := by
  have ht : g.d*i + g.b*j = g.d*g.offset m S + t := by
    apply Nat.eq_of_mul_eq_mul_left hm
    nlinarith only [congrArg (g.d * ·) hi,congrArg (g.b * ·) hj,congrArg (· * t) det]
  have hk : g.a*j + g.c*g.offset m S = g.c*i + k := by
    apply Nat.eq_of_mul_eq_mul_left hm
    nlinarith only [congrArg (g.c * ·) hi,congrArg (g.a * ·) hj,congrArg (· * k) det]
  rw [ht,hk]
  omega

theorem coordinates (hm : 0 < m)
    (ok : g.good m u) (ht : 0 < t) (ht' : t ≤ top)
    (hk : 0 < k) (hk' : k ≤ S) (h : t ≡ u*k [MOD m]) :
    ∃ i j, 0 < i ∧ i ≤ g.height m S ∧ 0 < j ∧ j ≤ g.width m S ∧
      g.d*i+g.b*j-g.d*g.offset m S = t ∧
      g.a*j+g.c*g.offset m S-g.c*i = k := by
  change ((Nat.beq (g.a*g.d+g.b*g.c) m && Nat.beq (g.a*u % m) (g.b % m)) &&
    Nat.beq ((g.c*u + g.d) % m) 0) = true at ok
  simp only [Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨det,ha⟩,hb⟩ := ok
  have hle : g.b*k < m*g.offset m S := by
    have hz : g.b * S / m < g.offset m S := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul hm,mul_comm _ m] at hz
    exact (Nat.mul_le_mul_left _ hk').trans_lt hz
  have hlt : g.b*k < g.a*t+m*g.offset m S := by omega
  have hu : g.b*k ≡ g.a*t+m*g.offset m S [MOD m] := by
    rw [Nat.modEq_add_modulus_mul_iff]
    refine Nat.ModEq.symm ((h.mul_left g.a).trans ?_)
    rw [← mul_assoc]
    exact Nat.ModEq.mul_right _ ha
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add hlt.le).mp hu
  have hv : m ∣ g.c*t + g.d*k := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine ((h.mul_left g.c).add_right _).trans ?_
    rw [← mul_assoc,← add_mul]
    exact (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hb) k).modEq_zero_nat
  obtain ⟨j,hj⟩ := hv
  refine ⟨i,j,?_,?_,?_,?_,g.recover hm det hi hj⟩
  · by_contra! he
    rw [show i=0 by omega,mul_zero] at hi
    omega
  · change i ≤ g.a*top/m + g.offset m S
    rw [← Nat.add_mul_div_left _ _ hm]
    refine (Nat.le_div_iff_mul_le hm).mpr ?_
    have hle' := Nat.mul_le_mul_left g.a ht'
    rw [mul_comm i m]
    nlinarith
  · by_contra! he
    rw [show j=0 by omega,mul_zero] at hj
    have hc : g.c=0 := (mul_eq_zero.mp (show g.c*t=0 by omega)).resolve_right ht.ne'
    have hd : g.d=0 := (mul_eq_zero.mp (show g.d*k=0 by omega)).resolve_right hk.ne'
    rw [hc,hd,mul_zero,mul_zero] at det
    omega
  · change j ≤ (g.c*top+g.d*S)/m
    rw [Nat.le_div_iff_mul_le hm,mul_comm j,← hj]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht') (Nat.mul_le_mul_left _ hk')

theorem check_ok {D E r : ℕ} (hD : 0 < D) (hr : 0 < r)
    (hm : 0 < m) (ht : 0 < t) (hk : 0 < k) (hk' : k ≤ S)
    (lt : t^4 < cap) (eq : D*r^4 + E*k^4 = t^4)
    (h : t ≡ u*k [MOD m]) (ok : g.check D E m u S) : False := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  have ht' : t ≤ top := under_top (n:=1) (by decide) (by simpa using lt)
  obtain ⟨i,j,h1,h2,h3,h4,he,hf⟩ := g.coordinates hm ok.1 ht ht' hk hk' h
  have ho := rangeOne_ok ok.2 h1 h2
  have hx := rangeOne_ok ho h3 h4
  change reject D E (g.d*i+g.b*j-g.d*g.offset m S) (g.a*j+g.c*g.offset m S-g.c*i) = true at hx
  rw [he,hf] at hx
  exact reject_ok hD hr lt eq hx

end Grid
end Ref939.High


namespace Ref939.High

variable {D E t k r m p b z u : ℕ}

/-- Divide the fourth-power congruence by k in the residue ring. -/
theorem ratio (hm : m ∣ D) (hu : (D*r^4).Coprime (E*k^4))
    (eq : D*r^4 + E*k^4 = t^4) :
    ∃ z : ℕ, t ≡ z*k [MOD m] ∧ z^4 ≡ E [MOD m] := by
  have hc : m.Coprime k := hu.of_dvd (dvd_mul_of_dvd_left hm _)
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _)
  let i := (k⁻¹ : ZMod m).val
  have hi : i*k ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    exact ZMod.val_inv_mul hc.symm
  have hz : t ≡ t*i*k [MOD m] := by
    rw [mul_assoc]
    simpa using (hi.mul_left t).symm
  refine ⟨t*i,hz,?_⟩
  apply Nat.ModEq.cancel_right_of_coprime (hc.pow_right 4).gcd_eq_one
  rw [← mul_pow]
  refine (hz.pow 4).symm.trans ?_
  rw [← eq,Nat.add_modEq_right_iff]
  exact dvd_mul_of_dvd_left hm _

/-- An elementary simple-root lifting criterion, even for a composite base. -/
theorem lift_four (hg : (4*u^3).Coprime p)
    (he : z ≡ u [MOD p]) (h : z^4 ≡ u^4 [MOD p^b]) : z ≡ u [MOD p^b] := by
  let a := z^3 + z^2*u + z*u^2 + u^3
  have ha : a ≡ 4*u^3 [MOD p] := by
    refine (((he.pow 3).add ((he.pow 2).mul_right u)).add
      (he.mul_right (u^2)) |>.add_right (u^3)).trans ?_
    ring_nf
    rfl
  have hcop : a.Coprime p := by
    rw [Nat.Coprime,ha.gcd_eq]
    exact hg
  apply Nat.ModEq.cancel_right_of_coprime (hcop.symm.pow_left b).gcd_eq_one
  let q := z^3*u + z^2*u^2 + z*u^3
  rw [show z*a = z^4+q by unfold a q; ring, show u*a = u^4+q by unfold a q; ring]
  exact h.add_right _

structure RootGrid where
  val : ℕ
  grid : Grid

def residues (p E : ℕ) (roots : List RootGrid) : Bool :=
  rangeOne (fun j =>
    let i := j.sub 1
    !((i.pow 4).mod p).beq (E.mod p) ||
      roots.any fun a => (a.val.mod p).beq i) p

theorem residues_ok {roots : List RootGrid} (hp : 0 < p) (hz : z^4 ≡ E [MOD p])
    (ok : residues p E roots) : ∃ a ∈ roots, z ≡ a.val [MOD p] := by
  unfold residues at ok
  have he := rangeOne_ok ok (Nat.succ_pos (z % p)) (Nat.mod_lt _ hp)
  change (!(Nat.beq (((z % p)^4) % p) (E % p)) ||
      roots.any fun a => Nat.beq (a.val % p) (z % p)) = true at he
  have hi : (z % p)^4 % p = E % p := ((Nat.mod_modEq z p).pow 4).trans hz
  simp only [hi,Nat.beq_refl,Bool.not_true,
    Bool.false_or,List.any_eq_true,Nat.beq_eq] at he
  obtain ⟨a,ha,h⟩ := he
  exact ⟨a,ha,h.symm⟩

def RootGrid.check (D E p b S : ℕ) (a : RootGrid) : Bool :=
  ((a.val.pow 4).mod (p.pow b)).beq (E.mod (p.pow b)) &&
  ((Nat.mul 4 (a.val.pow 3)).gcd p).beq 1 &&
  a.grid.check D E (p.pow b) a.val S

structure Branch where
  base : ℕ
  power : ℕ
  limit : ℕ
  roots : List RootGrid

def Branch.check (a : Branch) (D E : ℕ) : Bool :=
  Nat.ble 1 a.base && Nat.ble 1 a.power &&
  (D.mod (a.base.pow a.power)).beq 0 &&
  cap.ble (E.mul (a.limit.succ.pow 4)) &&
  residues a.base E a.roots &&
  a.roots.all (RootGrid.check D E a.base a.power a.limit)

theorem Branch.check_ok {a : Branch} (hD : 0 < D) (hE : 0 < E)
    (ht : 0 < t) (hr : 0 < r) (hk : 0 < k) (lt : t^4 < cap)
    (cop : (D*r^4).Coprime (E*k^4)) (eq : D*r^4 + E*k^4 = t^4)
    (h : a.check D E) : False := by
  rcases a with ⟨p,b,S,roots⟩
  change (((((Nat.ble 1 p && Nat.ble 1 b) && Nat.beq (D % (p^b)) 0) &&
    Nat.ble cap (E*(S+1)^4)) && residues p E roots) &&
    roots.all (RootGrid.check D E p b S)) = true at h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp,hb⟩,hd⟩,hh⟩,hy⟩,hw⟩ := h
  obtain ⟨z,hz,he⟩ := ratio (Nat.dvd_of_mod_eq_zero hd) cop eq
  have hm : 0 < p := hp
  have hu := Nat.ModEq.of_dvd (dvd_pow_self p (show b ≠ 0 by omega)) he
  obtain ⟨a,ha,hrz⟩ := residues_ok hm hu hy
  specialize hw a ha
  change ((Nat.beq (a.val^4 % (p^b)) (E % (p^b)) && Nat.beq (Nat.gcd (4*a.val^3) p) 1) &&
    a.grid.check D E (p^b) a.val S) = true at hw
  simp only [Bool.and_eq_true,Nat.beq_eq] at hw
  have hr' : a.val^4 ≡ E [MOD p^b] := hw.1.1
  have hq := lift_four hw.1.2 hrz (he.trans hr'.symm)
  have hs : k ≤ S := fourth_le hE (lt_of_le_of_lt (by omega) lt) hh
  exact a.grid.check_ok hD hr (by positivity) ht hk hs lt eq
    (hz.trans (hq.mul_right _)) hw.2

end Ref939.High


namespace Ref939.High

def twist (v w z : ℕ) : ℕ := ((z.pow 7).mul (w.pow 6)).mul (v.pow 5)
def cost (v w z : ℕ) : ℕ := ((z.pow 41).mul (w.pow 29)).mul (v.pow 16)

/-- Complete search of positive triples under a monotone cutoff. -/
def walk (B k a : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec
    (fun i => B.ble (a.mul (i.pow k)) || f i)
    (fun b next i => B.ble (a.mul (i.pow k)) ||
      (next i && next (i.add (Nat.shiftLeft 1 b))))

theorem walk_ok {B k a b lo u : ℕ} {f : ℕ → Bool}
    (ok : walk B k a f b lo) (low : lo ≤ u) (high : u < lo+2^b)
    (small : a * u^k < B) : f u := by
  induction b generalizing lo with
  | zero =>
    have e : lo = u := by simp at high; omega
    subst lo
    change (Nat.ble B (a*u^k) || f u) = true at ok
    simpa [Nat.ble_eq, not_le.mpr small] using ok
  | succ b ih =>
    have n : ¬ B ≤ a*lo^k :=
      not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.pow_le_pow_left low _)) small)
    change (Nat.ble B (a*lo^k) ||
      (walk B k a f b lo && walk B k a f b (lo+(1 <<< b)))) = true at ok
    simp only [Nat.ble_eq, Bool.or_eq_true, n, false_or, Bool.and_eq_true,
      Nat.shiftLeft_eq, one_mul] at ok
    rw [pow_succ] at high
    rcases lt_or_ge u (lo+2^b) with h|h
    · exact ih ok.1 low h
    · exact ih ok.2 h (by omega)

def scan (B : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  walk B 41 1 (fun z =>
    walk B 29 (z.pow 41) (fun w =>
      walk B 16 ((z.pow 41).mul (w.pow 29)) (fun v => f v w z) 15 1) 13 1) 11 1

variable {m x e t : ℕ}

theorem scan_ok {B : ℕ} {f : ℕ → ℕ → ℕ → Bool} (A : Form m) (hm : m < cap)
    (ok : scan B f) (small : cost A.v A.w A.z < B) : f A.v A.w A.z := by
  have hu := A.hu
  have hv := A.hv
  have hw := A.hw
  have hz := A.hz
  have hxyz : A.z^7*A.w^6*A.v^5 < cap := by
    apply lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hu 4))
    rwa [A.eq]
  have hzw := (Nat.le_mul_of_pos_right _ (pow_pos hv 5)).trans_lt hxyz
  have hz' : A.z < 1 + 2^11 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_right _ (pow_pos hw 6)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : cap ≤ (1+2^11)^7).trans (Nat.pow_le_pow_left hh _))
  have hw' : A.w < 1 + 2^13 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (pow_pos hz 7)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : cap ≤ (1+2^13)^6).trans (Nat.pow_le_pow_left hh _))
  have hv' : A.v < 1 + 2^15 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (by positivity : 0 < A.z^7*A.w^6)).trans_lt hxyz
    exact le.not_ge ((by decide +kernel : cap ≤ (1+2^15)^5).trans (Nat.pow_le_pow_left hh _))
  change A.z^41*A.w^29*A.v^16 < B at small
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos hv 16)).trans_lt small
  have h₂ : 1*A.z^41 < B := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hw 29)).trans_lt h₁
  unfold scan at ok
  have a := walk_ok ok hz hz' h₂
  have b := walk_ok a hw hw' h₁
  have h₃ := walk_ok (u:=A.v) b hv hv' small
  exact h₃

def skip (hint : ℕ → ℕ) (v w z : ℕ) : Bool :=
  (v.mul z).ble 1 ||
    let n := (v.mul w).mul z
    let j := hint n
    Nat.ble 2 j && (n.mod (j.mul j)).beq 0

theorem not_skip {hint : ℕ → ℕ} (A : Form m) (h : 1 < A.v*A.z) :
    skip hint A.v A.w A.z = false := by
  let n := A.v*A.w*A.z
  let j := hint n
  change (Nat.ble (A.v*A.z) 1 || (Nat.ble 2 j && Nat.beq (n % (j*j)) 0)) = false
  have h₀ : Nat.ble (A.v*A.z) 1 = false :=
    Bool.eq_false_iff.mpr fun h' => h.not_ge (Nat.ble_eq.mp h')
  rw [h₀,Bool.false_or]
  cases hj : Nat.ble 2 j with
  | false => rfl
  | true =>
    rw [Bool.true_and]
    apply Bool.eq_false_iff.mpr
    intro he
    have hu := Nat.isUnit_iff.mp (A.sf j (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp he)))
    have h₁ := Nat.ble_eq.mp hj
    omega

theorem twist_mod (X : Form x) (hx : x % 16 = 1) : twist X.v X.w X.z % 16 = 1 := by
  rw [← X.eq,Nat.mul_mod] at hx
  rcases (mod16_pow X.u).eq_or_lt with h|h
  · rwa [h,mul_one,Nat.mod_mod] at hx
  rw [show X.u^4 % 16=0 by omega,mul_zero,Nat.zero_mod] at hx
  contradiction

/-- Each interval uses one pair of strict cutoffs. -/
structure Bounds where
  count : ℕ
  xlim : ℕ → ℕ
  elim : ℕ → ℕ
  first : ℕ
  second : ℕ
  extra : ℕ → ℕ → ℕ → ℕ
  hint : ℕ → ℕ

namespace Bounds
variable (q : Bounds)

def eCost (v w z : ℕ) : ℕ :=
  (cost v w z).mul (Nat.shiftLeft 1 (q.extra v w z))

theorem cost_le (v w z : ℕ) : cost v w z ≤ q.eCost v w z := by
  change cost v w z ≤ cost v w z * (1 <<< q.extra v w z)
  rw [Nat.shiftLeft_eq,one_mul]
  exact Nat.le_mul_of_pos_right _ (by positivity)

def project (k : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i prev =>
    bif (q.xlim i).ble k then prev else Nat.max prev (q.elim i)

theorem project_ge {i k n : ℕ} (hi : i < n) (h : k < q.xlim i) :
    q.elim i ≤ q.project k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change q.elim i ≤
      (bif Nat.ble (q.xlim n) k then q.project k n else Nat.max (q.project k n) (q.elim n))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|le
    · rw [show Nat.ble (q.xlim i) k = false from Bool.eq_false_iff.mpr
        (fun hn => h.not_ge (Nat.ble_eq.mp hn))]
      exact le_max_right ..
    cases Nat.ble (q.xlim n) k
    · exact (ih le).trans (le_max_left ..)
    · exact ih le

def baseOK : Bool :=
  scan q.first (fun v w z =>
    !((twist v w z).mod 16).beq 1 || skip q.hint v w z) &&
  scan q.second (fun v w z => skip q.hint v w z || q.second.ble (q.eCost v w z))

theorem base_ok (X : Form x) (E : Form e) (hx : x < cap) (he : e < cap)
    (hm : x % 16 = 1) (hs : 1 < X.v*X.z) (ht : 1 < E.v*E.z)
    (ok : q.baseOK) :
    q.first ≤ cost X.v X.w X.z ∧ q.second ≤ q.eCost E.v E.w E.z := by
  unfold baseOK at ok
  rw [Bool.and_eq_true] at ok
  constructor
  · by_contra! hh
    have h := scan_ok X hx ok.1 hh
    change (!(Nat.beq (twist X.v X.w X.z % 16) 1) || skip q.hint X.v X.w X.z) = true at h
    rw [twist_mod X hm,not_skip X hs] at h
    contradiction
  · by_contra! hh
    have h := scan_ok E he ok.2 ((q.cost_le ..).trans_lt hh)
    rw [not_skip E ht,Bool.false_or,Nat.ble_eq] at h
    exact hh.not_ge h

def run (left right : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  scan right (fun v w z =>
    (cost v w z).ble left ||
    !((twist v w z).mod 16).beq 1 || skip q.hint v w z ||
    let bound := q.project (cost v w z) q.count
    scan bound fun V W Z =>
       bound.ble (q.eCost V W Z) || skip q.hint V W Z ||
         f (twist v w z) (twist V W Z))

theorem run_ok {left right i : ℕ} {f : ℕ → ℕ → Bool}
    (X : Form x) (E : Form e) (hx : x < cap) (he : e < cap)
    (hm : x % 16 = 1) (hs : 1 < X.v*X.z) (ht : 1 < E.v*E.z)
    (hi : i < q.count) (a : cost X.v X.w X.z < q.xlim i)
    (b : q.eCost E.v E.w E.z < q.elim i)
    (hl : left < cost X.v X.w X.z) (hr : cost X.v X.w X.z < right)
    (ok : q.run left right f) : f (twist X.v X.w X.z) (twist E.v E.w E.z) := by
  unfold run at ok
  have h := scan_ok X hx ok hr
  have hnr : (cost X.v X.w X.z).ble left = false :=
    Bool.eq_false_iff.mpr fun hab => hl.not_ge (Nat.ble_eq.mp hab)
  have hne : ((twist X.v X.w X.z).mod 16).beq 1 = true :=
    Nat.beq_eq.mpr (twist_mod X hm)
  simp only [hnr,hne,not_skip X hs,Bool.not_true,Bool.false_or] at h
  have hh := b.trans_le (q.project_ge hi a)
  have h' := scan_ok E he h ((q.cost_le ..).trans_lt hh)
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,not_skip E ht] at h'
  exact h'.resolve_left (fun hu => hu.elim hh.not_ge (by decide))

end Bounds
end Ref939.High


namespace Ref939.High.W

variable {p b D E C t k r u z : ℕ}

/-- For bounded p, one gcd with a small factorial certifies primality. -/
def depth (p : ℕ) :=
  bif p.ble 3 then 1 else
  bif p.ble 8 then 2 else
  bif p.ble 80 then 8 else
  bif p.ble 6560 then 80 else 172

def isPrime (p : ℕ) : Bool :=
  let q := depth p
  Nat.ble 2 p && p.ble (q.mul (q.add 2)) &&
    (p.gcd q.factorial).beq 1

theorem isPrime_ok (yes : isPrime p) : p.Prime := by
  let q := depth p
  change ((Nat.ble 2 p && Nat.ble p (q*(q+2))) && Nat.beq (p.gcd q.factorial) 1)
    = true at yes
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at yes
  obtain ⟨⟨hp,hb⟩,hh⟩ := yes
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp,?_⟩
  intro m hm hl hd
  have hle : m ≤ q := by
    by_contra! h
    have lt := Nat.mul_self_le_mul_self (show q+1 ≤ m from h)
    have hh : (q+1)*(q+1) ≤ q*(q+2) := lt.trans ((Nat.le_sqrt.mp hl).trans hb)
    nlinarith only [hh]
  have hy := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hle)
  rw [hh] at hy
  have := Nat.le_of_dvd (by decide : 0 < 1) hy
  omega

def exp4 (p : ℕ) : ℕ :=
  bif (p.mod 4).beq 1 then (p.sub 1).div 4 else (p.sub 1).div 2

theorem exp4_dvd (hp : p.Prime) : p-1 ∣ 4*exp4 p := by
  unfold exp4
  cases he : (p.mod 4).beq 1 with
  | true =>
    have hh : p % 4=1 := Nat.beq_eq.mp he
    refine ⟨1,?_⟩
    change 4*((p-1)/4)=(p-1)*1
    omega
  | false =>
    rcases hp.eq_two_or_odd with h|h
    · refine ⟨0,?_⟩
      change 4*((p-1)/2)=(p-1)*0
      omega
    · refine ⟨2,?_⟩
      change 4*((p-1)/2)=(p-1)*2
      omega

theorem fermat_four {n : ℕ} (hp : p.Prime) (hc : n.Coprime p) :
    (n^4)^exp4 p ≡ 1 [MOD p] := by
  obtain ⟨a,ha⟩ := exp4_dvd hp
  rw [← pow_mul,ha,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow a

theorem fourth_euler (hp : p.Prime) (ht : t.Coprime p) (hk : k.Coprime p)
    (h : C*t^4 ≡ E*k^4 [MOD p]) :
    (C % p)^exp4 p % p = (E % p)^exp4 p % p := by
  have hh := h.pow (exp4 p)
  rw [mul_pow,mul_pow] at hh
  have eq := (((fermat_four hp ht).symm.mul_left (C^exp4 p)).trans hh).trans
    ((fermat_four hp hk).mul_left _)
  rw [mul_one,mul_one] at eq
  exact (((Nat.mod_modEq C p).pow _).trans eq).trans ((Nat.mod_modEq E p).pow _).symm

def obstruction (D C E p : ℕ) : Bool :=
  (D.mod p).beq 0 && isPrime p &&
    !((((C.mod p).pow (exp4 p)).mod p).beq (((E.mod p).pow (exp4 p)).mod p))

theorem obstruction_ok (yes : obstruction D C E p) (ht : t.Coprime D)
    (hk : k.Coprime D) (h : C*t^4 ≡ E*k^4 [MOD D]) : False := by
  change ((Nat.beq (D % p) 0 && isPrime p) &&
    !(Nat.beq ((C % p)^exp4 p % p) ((E % p)^exp4 p % p))) = true at yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨hd,hp⟩,he⟩ := yes
  have hdiv := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hd)
  rw [fourth_euler (isPrime_ok hp) (ht.of_dvd_right hdiv) (hk.of_dvd_right hdiv)
    (Nat.ModEq.of_dvd hdiv h),Nat.beq_refl] at he
  contradiction

theorem scale_ratio (hm : p^b ∣ D) (hu : (D*r^4).Coprime (E*k^4))
    (eq : D*r^4 + E*k^4 = C*t^4) :
    ∃ z : ℕ, t ≡ z*k [MOD p^b] ∧ C*z^4 ≡ E [MOD p^b] := by
  have hc : (p^b).Coprime k := hu.of_dvd (dvd_mul_of_dvd_left hm _)
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _)
  let i := (k⁻¹ : ZMod (p^b)).val
  have hi : i*k ≡ 1 [MOD p^b] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    exact ZMod.val_inv_mul hc.symm
  have hz : t ≡ t*i*k [MOD p^b] := by
    rw [mul_assoc]
    simpa using (hi.mul_left t).symm
  refine ⟨t*i,hz,?_⟩
  apply Nat.ModEq.cancel_right_of_coprime (hc.pow_right 4).gcd_eq_one
  rw [mul_assoc,← mul_pow]
  refine ((hz.pow 4).symm.mul_left _).trans ?_
  rw [← eq,Nat.add_modEq_right_iff]
  exact dvd_mul_of_dvd_left hm _

private theorem two_signs {m a : ℕ} [Fact p.Prime] (hm : a ≤ m) (hp : p ∣ m)
    (h : (z : ZMod p)^2 = (a : ZMod p)^2) :
    z ≡ a [MOD p] ∨ z ≡ m-a [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,Nat.cast_sub hm,
    (ZMod.natCast_eq_zero_iff _ _).mpr hp,zero_sub]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ h

theorem signs {m a w : ℕ} (hp : p.Prime) (hm : p ∣ m) (ha : a ≤ m)
    (h : z^4 ≡ a^4 [MOD p])
    (other : p % 4=3 ∨ (w ≤ m ∧ p ∣ w^2+a^2)) :
    (z ≡ a [MOD p] ∨ z ≡ m-a [MOD p]) ∨
      (p % 4 ≠ 3 ∧ (z ≡ w [MOD p] ∨ z ≡ m-w [MOD p])) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf : ((z:ZMod p)^2)^2 = ((a:ZMod p)^2)^2 := by
    rw [← pow_mul,← pow_mul,show 2*2=4 by decide,← Nat.cast_pow,← Nat.cast_pow,
      ZMod.natCast_eq_natCast_iff]
    exact h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hf with he | he
  · exact Or.inl (two_signs ha hm he)
  by_cases hz : (a:ZMod p) = 0
  · have ht : (z:ZMod p)^2=(a:ZMod p)^2 := by simpa [hz] using he
    exact Or.inl (two_signs ha hm ht)
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨(z:ZMod p)/a,?_⟩
    rw [← sq,div_pow,he,neg_div,div_self (pow_ne_zero 2 hz)]
  have hne : p % 4 ≠ 3 := by
    simpa using FiniteField.isSquare_neg_one_iff.mp hs
  obtain ⟨hw,hd⟩ := other.resolve_left hne
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,add_eq_zero_iff_eq_neg] at hh
  exact Or.inr ⟨hne,two_signs hw hm (he.trans hh.symm)⟩

end Ref939.High.W


namespace Ref939.High.W

/-- Reject a reconstructed pair t,k by an exact integer fourth-root check. -/
def reject (C D E t k : ℕ) : Bool :=
  let c := C.mul (t.pow 4)
  let y := E.mul (k.pow 4)
  cap.ble c || c.ble y ||
    let x := c.sub y
    !(x.mod D).beq 0 ||
      let n := x.div D
      !(n.mod 16).ble 1 || !(n.mod 5).ble 1 ||
        !((rootAt n 19 0).pow 4).beq n


theorem reject_ok {C D E t k r : ℕ} (hD : 0 < D) (hr : 0 < r)
    (lt : C*t^4 < cap) (eq : D*r^4 + E*k^4 = C*t^4) (h : reject C D E t k) : False := by
  have hx : D*r^4 < cap := lt_of_le_of_lt (by omega) lt
  have hy : E*k^4 < C*t^4 := by rw [← eq]; exact Nat.lt_add_of_pos_left (by positivity)
  have hw : r < 0+2^19 := (under_top hD hx).trans_lt (by decide)
  have hh := rootAt_ok (by omega : 0 ≤ r) hw
  change (Nat.ble cap (C*t^4) || Nat.ble (C*t^4) (E*k^4) ||
    (!(Nat.beq ((C*t^4 - E*k^4) % D) 0) ||
      let n := (C*t^4 - E*k^4) / D
      !(Nat.ble (n % 16) 1) || !(Nat.ble (n % 5) 1) ||
        !(Nat.beq ((rootAt n 19 0)^4) n))) = true at h
  have he : C*t^4-E*k^4 = D*r^4 := by omega
  rw [he,Nat.mul_div_cancel_left _ hD,Nat.mul_mod_right] at h
  simp [Nat.ble_eq.mpr (mod16_pow r),Nat.ble_eq.mpr (mod5_pow r),
    Nat.ble_eq,lt.not_ge,hy.not_ge,hh] at h


namespace Grid
variable (g : Ref939.High.Grid)

def height (m T S : ℕ) : ℕ := ((g.a.mul T).div m).add (g.offset m S)
def width (m T S : ℕ) : ℕ := ((g.c.mul T).add (g.d.mul S)).div m

def check (C D E m u T S : ℕ) : Bool :=
  g.good m u &&
  rangeOne (fun i => rangeOne (fun j =>
    let t := ((g.d.mul i).add (g.b.mul j)).sub (g.d.mul (g.offset m S))
    let k := ((g.a.mul j).add (g.c.mul (g.offset m S))).sub (g.c.mul i)
    reject C D E t k) (width g m T S)) (height g m T S)

variable {m u T S t k i j : ℕ}

theorem coordinates (hm : 0 < m)
    (ok : g.good m u) (ht : 0 < t) (ht' : t ≤ T)
    (hk : 0 < k) (hk' : k ≤ S) (h : t ≡ u*k [MOD m]) :
    ∃ i j, 0 < i ∧ i ≤ height g m T S ∧ 0 < j ∧ j ≤ width g m T S ∧
      g.d*i+g.b*j-g.d*g.offset m S = t ∧
      g.a*j+g.c*g.offset m S-g.c*i = k := by
  change ((Nat.beq (g.a*g.d+g.b*g.c) m && Nat.beq (g.a*u % m) (g.b % m)) &&
    Nat.beq ((g.c*u + g.d) % m) 0) = true at ok
  simp only [Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨det,ha⟩,hb⟩ := ok
  have hle : g.b*k < m*g.offset m S := by
    have hz : g.b * S / m < g.offset m S := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul hm,mul_comm _ m] at hz
    exact (Nat.mul_le_mul_left _ hk').trans_lt hz
  have hlt : g.b*k < g.a*t+m*g.offset m S := by omega
  have hu : g.b*k ≡ g.a*t+m*g.offset m S [MOD m] := by
    rw [Nat.modEq_add_modulus_mul_iff]
    refine Nat.ModEq.symm ((h.mul_left g.a).trans ?_)
    rw [← mul_assoc]
    exact Nat.ModEq.mul_right _ ha
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add hlt.le).mp hu
  have hv : m ∣ g.c*t + g.d*k := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine ((h.mul_left g.c).add_right _).trans ?_
    rw [← mul_assoc,← add_mul]
    exact (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hb) k).modEq_zero_nat
  obtain ⟨j,hj⟩ := hv
  refine ⟨i,j,?_,?_,?_,?_,g.recover hm det hi hj⟩
  · by_contra! he
    rw [show i=0 by omega,mul_zero] at hi
    omega
  · change i ≤ g.a*T/m + g.offset m S
    rw [← Nat.add_mul_div_left _ _ hm]
    refine (Nat.le_div_iff_mul_le hm).mpr ?_
    have hle' := Nat.mul_le_mul_left g.a ht'
    rw [mul_comm i m]
    nlinarith
  · by_contra! he
    rw [show j=0 by omega,mul_zero] at hj
    have hc : g.c=0 := (mul_eq_zero.mp (show g.c*t=0 by omega)).resolve_right ht.ne'
    have hd : g.d=0 := (mul_eq_zero.mp (show g.d*k=0 by omega)).resolve_right hk.ne'
    rw [hc,hd,mul_zero,mul_zero] at det
    omega
  · change j ≤ (g.c*T+g.d*S)/m
    rw [Nat.le_div_iff_mul_le hm,mul_comm j,← hj]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht') (Nat.mul_le_mul_left _ hk')

theorem check_ok {C D E r : ℕ} (hD : 0 < D) (hr : 0 < r)
    (hm : 0 < m) (ht₀ : t ≤ T) (ht : 0 < t) (hk : 0 < k) (hk' : k ≤ S)
    (lt : C*t^4 < cap) (eq : D*r^4 + E*k^4 = C*t^4)
    (h : t ≡ u*k [MOD m]) (ok : check g C D E m u T S) : False := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨i,j,h1,h2,h3,h4,he,hf⟩ := coordinates g hm ok.1 ht ht₀ hk hk' h
  have ho := rangeOne_ok ok.2 h1 h2
  have hx := rangeOne_ok ho h3 h4
  change reject C D E (g.d*i+g.b*j-g.d*g.offset m S) (g.a*j+g.c*g.offset m S-g.c*i) = true at hx
  rw [he,hf] at hx
  exact reject_ok hD hr lt eq hx

end Grid
end Ref939.High.W


namespace Ref939.High.W

/-- Scale is the coefficient of the sum. The bound T has already been
    checked once, independently of the particular choice of summands. -/
structure Case (C T D E t r k : ℕ) : Prop where
  hc : 0 < C
  hd : 0 < D
  he : 0 < E
  ht : 0 < t
  hr : 0 < r
  hk : 0 < k
  ub : t ≤ T
  lt : C*t^4 < cap
  cop : (D*r^4).Coprime (E*k^4)
  eq : D*r^4 + E*k^4 = C*t^4

variable {C T D E t r k p b u S z : ℕ}

namespace Case
variable (h : Case C T D E t r k)
include h

theorem swap : Case C T E D t k r :=
  ⟨h.hc,h.he,h.hd,h.ht,h.hk,h.hr,h.ub,h.lt,h.cop.symm,(add_comm ..).trans h.eq⟩

theorem cop_sum : (D*r^4).Coprime (C*t^4) := by
  rw [← h.eq]
  exact Nat.coprime_self_add_right.mpr h.cop

theorem copDE : D.Coprime E := h.cop.of_dvd (dvd_mul_right ..) (dvd_mul_right ..)
theorem copDC : D.Coprime C := h.cop_sum.of_dvd (dvd_mul_right ..) (dvd_mul_right ..)

theorem no_residue (ok : obstruction D C E p) : False := by
  have ht : t.Coprime D := h.cop_sum.symm.of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _) (dvd_mul_right ..)
  have hk : k.Coprime D := h.cop.symm.of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _) (dvd_mul_right ..)
  apply obstruction_ok ok ht hk
  rw [← h.eq,Nat.add_modEq_right_iff]
  exact dvd_mul_right ..

theorem no_negative (ok : obstruction C D (p-E % p) p) : False := by
  change ((Nat.beq (C % p) 0 && isPrime p) &&
    !(Nat.beq ((D % p)^exp4 p % p) (((p-E % p) % p)^exp4 p % p))) = true at ok
  simp only [Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨hdiv,hs⟩,hno⟩ := ok
  have hp := isPrime_ok hs
  have hd := Nat.dvd_of_mod_eq_zero hdiv
  have hr : r.Coprime p := h.cop_sum.of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _)
    (dvd_mul_of_dvd_left hd _)
  have hk : k.Coprime p := h.swap.cop_sum.of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _)
    (dvd_mul_of_dvd_left hd _)
  have hc : D*r^4 ≡ (p-E % p)*k^4 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (E*k^4)
    rw [h.eq,← add_mul]
    refine (dvd_mul_of_dvd_left hd (t^4)).modEq_zero_nat.trans ?_
    refine Nat.ModEq.symm (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ?_ _))
    have hu : p-E % p + E % p = p := Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le
    rw [← Nat.modEq_zero_iff_dvd]
    exact (((Nat.mod_modEq E p).symm.add_left _).trans
      (hu.symm ▸ (dvd_refl p).modEq_zero_nat))
  rw [fourth_euler hp hr hk hc,Nat.beq_refl] at hno
  contradiction

end Case

/-- The two stored positive coordinates determine the other
    two modulo m. The resulting determinant is always checked. -/
structure Short where
  a : ℕ
  c : ℕ

def Short.grid (v : Short) (m u : ℕ) : Ref939.High.Grid :=
  ⟨v.a,(v.a.mul u).mod m,v.c,m.sub ((v.c.mul u).mod m)⟩

def Short.test (v : Short) (C T D E p b u S : ℕ) : Bool :=
  let m := p.pow b
  ((C.mul (u.pow 4)).mod m).beq (E.mod m) &&
  ((Nat.mul 4 (u.pow 3)).gcd p).beq 1 &&
  Grid.check (v.grid m u) C D E m u T S

theorem Short.no_hit {v : Short} (h : Case C T D E t r k)
    (hp : 0 < p) (hd : p^b ∣ D) (hk : k ≤ S)
    (hz : t ≡ z*k [MOD p^b]) (hu : C*z^4 ≡ E [MOD p^b])
    (he : z ≡ u [MOD p]) (ok : v.test C T D E p b u S) : False := by
  change ((Nat.beq (C*u^4 % p^b) (E % p^b) && Nat.beq (Nat.gcd (4*u^3) p) 1) &&
    Grid.check (v.grid (p^b) u) C D E (p^b) u T S) = true at ok
  simp only [Bool.and_eq_true,Nat.beq_eq] at ok
  have hr : C*u^4 ≡ E [MOD p^b] := ok.1.1
  have hx := Nat.ModEq.cancel_left_of_coprime (h.copDC.of_dvd_left hd).gcd_eq_one
    (hu.trans hr.symm)
  have hf := lift_four ok.1.2 he hx
  exact Grid.check_ok _ h.hd h.hr (by positivity) h.ub h.ht h.hk hk h.lt h.eq
    (hz.trans (hf.mul_right _)) ok.2

structure Double where
  root : ℕ
  plus : Short
  minus : Short

def Double.test (a : Double) (C T D E p b S : ℕ) : Bool :=
  a.root.ble (p.pow b) && a.plus.test C T D E p b a.root S &&
    a.minus.test C T D E p b ((p.pow b).sub a.root) S

theorem Double.no_hit {a : Double} (h : Case C T D E t r k)
    (hp : 0 < p) (hd : p^b ∣ D) (hk : k ≤ S)
    (hz : t ≡ z*k [MOD p^b]) (hu : C*z^4 ≡ E [MOD p^b])
    (he : z ≡ a.root [MOD p] ∨ z ≡ p^b-a.root [MOD p])
    (ok : a.test C T D E p b S) : False := by
  unfold test at ok
  simp only [Bool.and_eq_true] at ok
  rcases he with he|he
  · exact Short.no_hit h hp hd hk hz hu he ok.1.2
  · exact Short.no_hit h hp hd hk hz hu he ok.2

structure Lift where
  p : ℕ
  b : ℕ
  bound : ℕ
  left : Double
  right : Double

def Lift.test (a : Lift) (C T D E : ℕ) : Bool :=
  isPrime a.p && Nat.ble 1 a.b &&
  (D.mod (a.p.pow a.b)).beq 0 && (C.mul (T.pow 4)).succ.ble (E.mul (a.bound.succ.pow 4)) &&
  a.left.test C T D E a.p a.b a.bound &&
  ((a.p.mod 4).beq 3 ||
    ((((a.right.root.pow 2).add (a.left.root.pow 2)).mod a.p).beq 0 &&
      a.right.test C T D E a.p a.b a.bound))

theorem Lift.no_hit {a : Lift} (h : Case C T D E t r k) (ok : a.test C T D E) : False := by
  rcases a with ⟨p,b,S,f,g⟩
  change (((((isPrime p && Nat.ble 1 b) && Nat.beq (D % (p^b)) 0) &&
      Nat.ble (C*T^4+1) (E*(S+1)^4)) && f.test C T D E p b S) &&
      (Nat.beq (p % 4) 3 ||
        (Nat.beq ((g.root^2+f.root^2) % p) 0 && g.test C T D E p b S))) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,hc⟩,hf⟩,hg⟩ := ok
  have hp := isPrime_ok ha
  have hm := Nat.dvd_of_mod_eq_zero hd
  have hk : k ≤ S := by
    have la : E*k^4 ≤ C*T^4 := by
      apply le_trans _ (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.ub 4))
      rw [← h.eq]
      exact Nat.le_add_left ..
    by_contra! hb
    exact (Nat.not_succ_le_self _)
      (hc.trans ((Nat.mul_le_mul_left E (Nat.pow_le_pow_left hb 4)).trans la))
  obtain ⟨z,hz,hu⟩ := scale_ratio hm h.cop h.eq
  have hl := hf
  unfold Double.test Short.test at hl
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hl
  have hroot : C*f.root^4 ≡ E [MOD p^b] := hl.1.2.1.1
  have hx := Nat.ModEq.cancel_left_of_coprime (h.copDC.of_dvd_left hm).gcd_eq_one
    (hu.trans hroot.symm)
  have ht : p ∣ p^b := dvd_pow_self p (by omega)
  have hs : p % 4=3 ∨ (g.root ≤ p^b ∧ p ∣ g.root^2+f.root^2) := by
    rcases hg with he|⟨he,hg⟩
    · exact Or.inl he
    unfold Double.test at hg
    simp only [Bool.and_eq_true,Nat.ble_eq] at hg
    exact Or.inr ⟨hg.1.1,Nat.dvd_of_mod_eq_zero he⟩
  rcases signs hp ht hl.1.1 (Nat.ModEq.of_dvd ht hx) hs with he|⟨hne,he⟩
  · exact Double.no_hit h hp.pos hm hk hz hu he hf
  · exact Double.no_hit h hp.pos hm hk hz hu he (hg.resolve_left hne).2

end Ref939.High.W


namespace Ref939.High.W

def cost3 (v w z : ℕ) : ℕ :=
  let a := bif (w.mod 3).beq 0 then 36 else 0
  let b := bif (v.mod 5).beq 0 then 65 else 0
  let c := bif (z.mod 7).beq 0 then 53 else 0
  ((a : ℕ).add b).add c

def cost2 (v w z : ℕ) : ℕ :=
  bif (v.mod 2).beq 0 then 0 else
  bif (w.mod 2).beq 0 then 35 else
  bif (z.mod 2).beq 0 then 22 else 21

def weightX (v w z : ℕ) : ℕ :=
  (cost v w z).shiftLeft (cost3 v w z)

def weightE (v w z : ℕ) : ℕ :=
  (cost v w z).shiftLeft ((cost3 v w z).add (cost2 v w z))

theorem cost_le_x (v w z : ℕ) : cost v w z ≤ weightX v w z := by
  change cost v w z ≤ cost v w z <<< cost3 v w z
  rw [Nat.shiftLeft_eq]
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem cost_le_e (v w z : ℕ) : cost v w z ≤ weightE v w z := by
  change cost v w z ≤ cost v w z <<< (cost3 v w z + cost2 v w z)
  rw [Nat.shiftLeft_eq]
  exact Nat.le_mul_of_pos_right _ (by positivity)

structure Window where
  C : ℕ
  T : ℕ
  K : ℕ
  h : ℕ
  R : ℕ
  P : ℕ
  first : ℕ
  second : ℕ
  L : ℕ
  nsq : Bool
  root : ℕ → ℕ
  cut : ℕ → ℕ
  row : ℕ → ℕ
  hint : ℕ → ℕ
  code : ℕ → ℕ → ℕ
  data : ℕ → Lift

namespace Window
variable (l : Window)
variable {D E t r k : ℕ}

/-- Check an individual pair. The tables provide witnesses only. -/
def test (D E : ℕ) : Bool :=
  !((D.gcd E).beq 1) ||
    let i := l.code D E
    let j := i.div 8
    bif (i.mod 8).beq 0 then (l.data j).test l.C l.T D E else
    bif (i.mod 8).beq 1 then (l.data j).test l.C l.T E D else
    bif (i.mod 8).beq 2 then obstruction D l.C E j else
    bif (i.mod 8).beq 3 then obstruction E l.C D j else
    obstruction l.C D (j.sub (E.mod j)) j

theorem test_ok (h : Case l.C l.T D E t r k) (ok : l.test D E) : False := by
  unfold test at ok
  rw [h.copDE.gcd_eq_one,Nat.beq_refl,Bool.not_true,Bool.false_or] at ok
  dsimp only at ok
  let i := l.code D E
  let j := i.div 8
  cases h₀ : (i.mod 8).beq 0 with
  | true =>
    rw [h₀] at ok
    exact Lift.no_hit (a:=l.data j) h ok
  | false =>
    rw [h₀,Bool.cond_false] at ok
    cases h₁ : (i.mod 8).beq 1 with
    | true =>
      rw [h₁] at ok
      exact Lift.no_hit (a:=l.data j) h.swap ok
    | false =>
      rw [h₁,Bool.cond_false] at ok
      cases h₂ : (i.mod 8).beq 2 with
      | true =>
        rw [h₂] at ok
        exact h.no_residue (p:=j) ok
      | false =>
        rw [h₂,Bool.cond_false] at ok
        cases h₃ : (i.mod 8).beq 3 with
        | true =>
          rw [h₃] at ok
          exact h.swap.no_residue (p:=j) ok
        | false =>
          rw [h₃] at ok
          exact h.no_negative (p:=j) ok

def miss (v w z : ℕ) : Bool :=
  (l.nsq && (v.mul z).ble 1) ||
  cap.ble (twist v w z) ||
  !(((twist v w z).gcd l.C).beq 1) ||
    let n := (v.mul w).mul z
    let j := l.hint n
    Nat.ble 2 j && (n.mod (j.mul j)).beq 0

def oddMiss (v w z : ℕ) : Bool :=
  !((twist v w z).mod 16).beq (l.C.mod 16) || l.miss v w z

variable {x : ℕ}

theorem live (X : Form x) (hx : x < cap) (hc : x.Coprime l.C)
    (hs : l.nsq → 1 < X.v*X.z) :
    l.miss X.v X.w X.z = false := by
  let n := X.v*X.w*X.z
  let j := l.hint n
  let d := twist X.v X.w X.z
  have td : d*X.u^4 = x := X.eq
  have hd : d < cap := (Nat.le_mul_of_pos_right _ (pow_pos X.hu 4)).trans_lt (td.trans_lt hx)
  have hg : d.Coprime l.C := hc.of_dvd_left (dvd_of_mul_right_eq _ td)
  change (((l.nsq && Nat.ble (X.v*X.z) 1) || Nat.ble cap d || !(Nat.beq (d.gcd l.C) 1))
    || (Nat.ble 2 j && Nat.beq (n % (j*j)) 0)) = false
  have h0 : (l.nsq && Nat.ble (X.v*X.z) 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    rw [Bool.and_eq_true,Nat.ble_eq] at hb
    exact (hs hb.1).not_ge hb.2
  have h1 : Nat.ble cap d = false := Bool.eq_false_iff.mpr fun h => hd.not_ge (Nat.ble_eq.mp h)
  rw [h0,h1,hg.gcd_eq_one,Nat.beq_refl,Bool.not_true]
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at he
  have hu := Nat.isUnit_iff.mp (X.sf j (Nat.dvd_of_mod_eq_zero he.2))
  omega

theorem odd_live (X : Form x) (hx : x < cap) (hc : x.Coprime l.C)
    (hs : l.nsq → 1 < X.v*X.z)
    (hm : twist X.v X.w X.z % 16=l.C % 16) :
    l.oddMiss X.v X.w X.z = false := by
  unfold oddMiss
  rw [l.live X hx hc hs,show ((twist X.v X.w X.z).mod 16).beq (l.C.mod 16) = true
    from Nat.beq_eq.mpr hm]
  rfl

def baseOK : Bool :=
  scan l.first (fun v w z => l.oddMiss v w z || l.first.ble (weightX v w z)) &&
  scan l.second (fun v w z => l.miss v w z || l.second.ble (weightE v w z))

theorem base_low {e : ℕ} (X : Form x) (Y : Form e) (hx : x < cap) (he : e < cap)
    (hcx : x.Coprime l.C) (hce : e.Coprime l.C)
    (hs : l.nsq → 1 < X.v*X.z) (ht : l.nsq → 1 < Y.v*Y.z)
    (hm : twist X.v X.w X.z % 16=l.C % 16) (ok : l.baseOK) :
    l.first ≤ weightX X.v X.w X.z ∧ l.second ≤ weightE Y.v Y.w Y.z := by
  unfold baseOK at ok
  rw [Bool.and_eq_true] at ok
  constructor
  · by_contra! hh
    have h := scan_ok X hx ok.1 ((cost_le_x ..).trans_lt hh)
    rw [l.odd_live X hx hcx hs hm,Bool.false_or,Nat.ble_eq] at h
    exact hh.not_ge h
  · by_contra! hh
    have h := scan_ok Y he ok.2 ((cost_le_e ..).trans_lt hh)
    rw [l.live Y he hce ht,Bool.false_or,Nat.ble_eq] at h
    exact hh.not_ge h

def right (i : ℕ) := l.R-(i+1)
def rootOK (i : ℕ) := Nat.ble (l.P^2*(l.R-i)) (l.root i ^ 2*l.R)
def totalA := 2^(7*l.h)*l.K*l.P^151
def totalB (i : ℕ) := 2^440*(l.root i+l.root (l.right i))^151
def leftA (i k : ℕ) := 2^(7*l.h)*k*i^83*l.P^151
def rightA (i k : ℕ) := 2^(7*l.h+103)*k*(l.right i)^83*l.P^151
def limit (i : ℕ) := 2^440*l.R^83*(l.P+l.root i)^151

def cell (i : ℕ) : Bool :=
  l.rootOK i && l.rootOK (l.right i) &&
    ((l.totalB i).ble l.totalA ||
     (l.limit i).ble (l.leftA i l.first) ||
     (l.limit (l.right i)).ble (l.rightA i l.second) ||
       ((l.limit i).ble (l.leftA i (2^l.cut i)) &&
        (l.limit (l.right i)).ble (l.rightA i (2^l.row (l.cut i-1))) &&
        (l.cut i).ble l.L))

def checked : Bool :=
  l.baseOK && rangeOne (fun j => l.cell (j-1)) l.R &&
    rangeOne (fun j => (l.row j).ble (l.row (j-1))) (l.L-1)

theorem entry {i : ℕ} (ok : l.checked) (hi : i < l.R) : l.cell i := by
  unfold checked at ok
  simp only [Bool.and_eq_true] at ok
  have h := rangeOne_ok ok.1.2 (Nat.succ_pos i) hi
  exact h

theorem root_ok {i : ℕ} (ok : l.checked) (hi : i < l.R) :
    l.P^2*(l.R-i) ≤ l.root i ^ 2 * l.R ∧
    l.P^2*(l.R-l.right i) ≤ l.root (l.right i) ^ 2 * l.R := by
  have h := l.entry ok hi
  unfold cell at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.ble_eq.mp h.1.1,Nat.ble_eq.mp h.1.2⟩

theorem row_anti {a b : ℕ} (ok : l.checked) (hb : b < l.L) (hle : a ≤ b) :
    l.row b ≤ l.row a := by
  unfold checked at ok
  simp only [Bool.and_eq_true] at ok
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero hle]
  | succ b ih =>
    rcases hle.eq_or_lt with rfl|hlt
    · exact le_rfl
    have h := rangeOne_ok ok.2 (Nat.succ_pos b) (by omega)
    rw [Nat.ble_eq,Nat.succ_sub_one] at h
    exact h.trans (ih (by omega) (by omega))

structure Permits (i a b : ℕ) : Prop where
  total : l.totalA < l.totalB i
  odd : l.leftA i a < l.limit i
  even : l.rightA i b < l.limit (l.right i)

theorem permits {i a b : ℕ} (ha : l.first ≤ a) (hb : l.second ≤ b) (ha' : 0 < a)
    (ok : l.checked) (hi : i < l.R) (h : l.Permits i a b) :
    a < 2^l.L ∧ b < 2^l.row a.log2 := by
  have hx : Monotone (l.leftA i) := fun _ _ hle =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))
  have he : Monotone (l.rightA i) := fun _ _ hle =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))
  have hcheck := l.entry ok hi
  unfold cell at hcheck
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hcheck
  rcases hcheck.2 with ((ht|hl)|hr)|⟨⟨hl,hr⟩,hm⟩
  · exact False.elim (h.total.not_ge ht)
  · exact False.elim (h.odd.not_ge (hl.trans (hx ha)))
  · exact False.elim (h.even.not_ge (hr.trans (he hb)))
  have la : a < 2^l.cut i := lt_of_not_ge fun h' => h.odd.not_ge (hl.trans (hx h'))
  have lb : b < 2^l.row (l.cut i-1) := lt_of_not_ge fun h' => h.even.not_ge (hr.trans (he h'))
  have ll : a.log2 < l.cut i := by
    by_contra! h'
    exact la.not_ge ((Nat.pow_le_pow_right (by decide) h').trans (Nat.log2_self_le ha'.ne'))
  exact ⟨la.trans_le (Nat.pow_le_pow_right (by decide) hm),
    lb.trans_le (Nat.pow_le_pow_right (by decide) (l.row_anti ok (by omega) (by omega)))⟩

end Window
end Ref939.High.W


namespace Ref939.High.W

variable {x e t u k : ℕ}

theorem odd_four {n : ℕ} (h : ¬2 ∣ n) : n^4 ≡ 1 [MOD 16] := by
  have odd : ¬ 2 ∣ n % 16 := fun d => h (((Nat.mod_modEq n 16).dvd_iff (by decide)).mp d)
  have aux : ∀ i : Fin 16, ¬ 2 ∣ i.val → i.val^4 % 16 = 1 := by decide +kernel
  change n^4 % 16 = 1
  rw [Nat.pow_mod]
  exact aux ⟨_,Nat.mod_lt _ (by decide)⟩ odd

theorem odd_eight {n : ℕ} (h : ¬ 2 ∣ n) : n^8 ≡ 1 [MOD 16] := by
  rw [show 8=4*2 by decide,pow_mul]
  simpa using (odd_four h).pow 2

/-- Given the target residue, each pair w,z permits just one v modulo 16. -/
def seed (C w z : ℕ) := ((C.mul (w.pow 2)).mul z).mod 16

theorem seed_eq (X : Form x) {C : ℕ} (hv : ¬ 2 ∣ X.v) (hw : ¬2 ∣ X.w) (hz : ¬2 ∣ X.z)
    (hm : twist X.v X.w X.z % 16 = C % 16) :
    seed C X.w X.z = X.v % 16 := by
  have h : C ≡ X.z^7*X.w^6*X.v^5 [MOD 16] := hm.symm
  have hf := odd_four hv
  change C*X.w^2*X.z ≡ X.v [MOD 16]
  refine ((h.mul_right _).mul_right _).trans ?_
  rw [show X.z^7*X.w^6*X.v^5*X.w^2*X.z = X.z^8*X.w^8*X.v^4*X.v by ring]
  simpa using (((odd_eight hz).mul (odd_eight hw)).mul hf).mul_right X.v

def stride (B a s : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec
    (fun i =>
      let v := s.add (i.mul 16)
      B.ble (a.mul (v.pow 16)) || f v)
    (fun b next i => B.ble (a.mul ((s.add (i.mul 16)).pow 16)) ||
      (next i && next (i.add (Nat.shiftLeft 1 b))))

theorem stride_ok {B a s b lo : ℕ} {f : ℕ → Bool} (ok : stride B a s f b lo)
    (low : lo ≤ u) (high : u < lo+2^b) (small : a*(s+u*16)^16 < B) : f (s+u*16) := by
  induction b generalizing lo with
  | zero =>
    have e : lo = u := by simp at high; omega
    subst lo
    change (Nat.ble B (a*(s+u*16)^16) || f (s+u*16)) = true at ok
    simpa [Nat.ble_eq,not_le.mpr small] using ok
  | succ b ih =>
    have n : ¬ B ≤ a*(s+lo*16)^16 :=
      not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left a
        (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _) _)) small)
    change (Nat.ble B (a*(s+lo*16)^16) ||
      (stride B a s f b lo && stride B a s f b (lo+(1 <<< b)))) = true at ok
    simp only [Nat.ble_eq,Bool.or_eq_true,n,false_or,Bool.and_eq_true,
      Nat.shiftLeft_eq,one_mul] at ok
    rw [pow_succ] at high
    rcases lt_or_ge u (lo+2^b) with h|h
    · exact ih ok.1 low h
    · exact ih ok.2 h (by omega)

def scanX (B C : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  walk B 41 1 (fun z => (z.mod 2).beq 0 ||
    walk B 29 (z.pow 41) (fun w => (w.mod 2).beq 0 ||
      stride B ((z.pow 41).mul (w.pow 29)) (seed C w z) (fun v => f v w z) 11 0)
        13 1) 11 1

theorem scanX_ok {B C : ℕ} {f : ℕ → ℕ → ℕ → Bool} (X : Form x) (hx : x < cap)
    (ho : ¬2 ∣ x) (hm : twist X.v X.w X.z % 16 = C % 16)
    (ok : scanX B C f) (small : cost X.v X.w X.z < B) : f X.v X.w X.z := by
  have hu := X.hu
  have hv := X.hv
  have hw := X.hw
  have hz := X.hz
  have nv : ¬2 ∣ X.v := fun h => ho ((dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left h X.w) X.z).trans X.support)
  have nw : ¬2 ∣ X.w := fun h => ho ((dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h X.v) X.z).trans X.support)
  have nz : ¬2 ∣ X.z := fun h => ho ((dvd_mul_of_dvd_right h (X.v*X.w)).trans X.support)
  have hxyz : X.z^7*X.w^6*X.v^5 < cap := by
    apply lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hu 4))
    rwa [X.eq]
  have hzw := (Nat.le_mul_of_pos_right _ (pow_pos hv 5)).trans_lt hxyz
  have hz' : X.z < 1 + 2^11 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_right _ (pow_pos hw 6)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : cap ≤ (1+2^11)^7).trans (Nat.pow_le_pow_left hh _))
  have hw' : X.w < 1 + 2^13 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (pow_pos hz 7)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : cap ≤ (1+2^13)^6).trans (Nat.pow_le_pow_left hh _))
  have hv' : X.v/16 < 0 + 2^11 := by
    by_contra! hh
    have hl : 2^15 ≤ X.v := by omega
    have le := (Nat.le_mul_of_pos_left _ (by positivity : 0 < X.z^7*X.w^6)).trans_lt hxyz
    exact le.not_ge ((by decide +kernel : cap ≤ (2^15)^5).trans (Nat.pow_le_pow_left hl _))
  change X.z^41*X.w^29*X.v^16 < B at small
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos hv 16)).trans_lt small
  have h₂ : 1*X.z^41 < B := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hw 29)).trans_lt h₁
  unfold scanX at ok
  have a := walk_ok ok hz hz' h₂
  rw [Bool.or_eq_true,Nat.beq_eq] at a
  have b := walk_ok (a.resolve_left (fun h => nz (Nat.dvd_of_mod_eq_zero h))) hw hw' h₁
  rw [Bool.or_eq_true,Nat.beq_eq] at b
  have heq : seed C X.w X.z + X.v/16*16 = X.v := by
    rw [seed_eq X nv nw nz hm]
    omega
  have h₃ := stride_ok (u:=X.v/16)
    (b.resolve_left (fun h => nw (Nat.dvd_of_mod_eq_zero h))) (Nat.zero_le _) hv'
    (by rw [heq]; exact small)
  rw [heq] at h₃
  exact h₃

namespace Window
variable (l : Window)

structure Sample (x e t : ℕ) (X : Form x) (Y : Form e) : Prop where
  h : Case l.C l.T (twist X.v X.w X.z) (twist Y.v Y.w Y.z) t X.u Y.u
  hx : x < cap
  he : e < cap
  odd : ¬2 ∣ x
  xok : l.oddMiss X.v X.w X.z = false
  eok : l.miss Y.v Y.w Y.z = false
  hm : twist X.v X.w X.z % 16 = l.C % 16
  hi : weightE Y.v Y.w Y.z < 2^l.row (weightX X.v X.w X.z).log2

def Tile (a b c d : ℕ) : Prop :=
  ∀ {x e t : ℕ} (X : Form x) (Y : Form e), l.Sample x e t X Y →
    a ≤ weightX X.v X.w X.z → weightX X.v X.w X.z < b →
    c ≤ weightE Y.v Y.w Y.z → weightE Y.v Y.w Y.z < d → False

def run (a b c d : ℕ) : Bool :=
  scanX b l.C fun v w z =>
    l.oddMiss v w z ||
      let i := weightX v w z
      i.succ.ble a || b.ble i ||
        let bound := Nat.min d (Nat.shiftLeft 1 (l.row i.log2))
        scan bound fun V W Z =>
          l.miss V W Z ||
            let j := weightE V W Z
            j.succ.ble c || bound.ble j ||
              l.test (twist v w z) (twist V W Z)

variable {a b c d i : ℕ}

theorem verified (h : l.run a b c d) : l.Tile a b c d := by
  intro x e t X Y g hx hx' he he'
  unfold run at h
  have ho := scanX_ok X g.hx g.odd g.hm h ((cost_le_x ..).trans_lt hx')
  rw [g.xok,Bool.false_or] at ho
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at ho
  have hb : weightE Y.v Y.w Y.z < Nat.min d
      (Nat.shiftLeft 1 (l.row (weightX X.v X.w X.z).log2)) := by
    change weightE Y.v Y.w Y.z < min d (1 <<< l.row (weightX X.v X.w X.z).log2)
    rw [Nat.shiftLeft_eq,one_mul]
    exact lt_min he' g.hi
  have hy := scan_ok Y g.he (ho.resolve_left (fun o => o.elim (Nat.not_succ_le_self _
    ∘ (fun t => le_trans t hx)) hx'.not_ge)) ((cost_le_e ..).trans_lt hb)
  rw [g.eok,Bool.false_or] at hy
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at hy
  apply l.test_ok g.h
  exact hy.resolve_left fun o => o.elim
    (fun p => Nat.not_succ_le_self _ (p.trans he)) hb.not_ge

theorem mergeX (left : l.Tile a i c d) (right : l.Tile i b c d) : l.Tile a b c d := by
  intro x e t X E g hx hx' he he'
  rcases lt_or_ge (weightX X.v X.w X.z) i with h|h
  · exact left X E g hx h he he'
  exact right X E g h hx' he he'

theorem mergeE (left : l.Tile a b c i) (right : l.Tile a b i d) : l.Tile a b c d := by
  intro x e t X E g hx hx' he he'
  rcases lt_or_ge (weightE E.v E.w E.z) i with h|h
  · exact left X E g hx hx' he h
  exact right X E g hx hx' h he'

end Window
end Ref939.High.W

namespace Ref939.High.W

def squareHint (n : ℕ) : ℕ :=
  let a := n.gcd 5397346292805549782720214077673687806275517530364350655459511599582614290
  a.gcd (n.div a)

end Ref939.High.W
