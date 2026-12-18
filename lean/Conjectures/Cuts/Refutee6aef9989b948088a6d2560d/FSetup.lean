import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.H66Cover

namespace Ref939.High.W.Mid

def band : ℕ := 2^66

/-- Store the coefficient and its square tag. The tag is checked on every lookup. -/
def record (v w z : ℕ) : ℕ :=
  ((twist v w z).mul 2).add (bif (v.mul z).ble 1 then 1 else 0)

def leastE (v w z : ℕ) : ℕ :=
  let d := twist v w z
  bif (d.mod 2).beq 0 then d else d.mul 16

structure Catalog where
  price : ℕ → ℕ → ℕ → ℕ
  count : ℕ → ℕ
  index : ℕ → ℕ
  value : ℕ → ℕ

variable {e x : ℕ}

theorem coefficient_le (E : Form e) : twist E.v E.w E.z ≤ e :=
  (Nat.le_mul_of_pos_right _ (pow_pos E.hu 4)).trans_eq E.eq

theorem leastE_le (E : Form e) (he : 16 ∣ e) : leastE E.v E.w E.z ≤ e := by
  let d := twist E.v E.w E.z
  have eq : d*E.u^4 = e := E.eq
  unfold leastE
  dsimp only
  cases h : (d.mod 2).beq 0 with
  | true =>
    exact coefficient_le E
  | false =>
    have hd : ¬ 2 ∣ d := fun p => by
      rw [show (d.mod 2).beq 0 = true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd p)] at h
      contradiction
    have he' : 2 ∣ d*E.u^4 := by rw [eq]; omega
    have hu := Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp he').resolve_left hd)
    have hl := Nat.le_of_dvd E.hu hu
    exact (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hl 4)).trans_eq eq

def scanD (a b : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  walk band 7 1 (fun z => z.succ.ble a || b.ble z ||
    walk band 6 (z.pow 7) (fun w =>
      walk band 5 ((z.pow 7).mul (w.pow 6)) (fun v => f v w z) 14 1) 11 1) 10 1

theorem scanD_ok {a b : ℕ} {f : ℕ → ℕ → ℕ → Bool} (E : Form e) (he : e < band)
    (l : a ≤ E.z) (u : E.z < b) (ok : scanD a b f) : f E.v E.w E.z := by
  have hv := E.hv
  have hw := E.hw
  have hz := E.hz
  have hxyz : E.z^7*E.w^6*E.v^5 < band := (coefficient_le E).trans_lt he
  have hzw := (Nat.le_mul_of_pos_right _ (pow_pos hv 5)).trans_lt hxyz
  have hz' : E.z < 1 + 2^10 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_right _ (pow_pos hw 6)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : band ≤ (1+2^10)^7).trans (Nat.pow_le_pow_left hh _))
  have hw' : E.w < 1 + 2^11 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (pow_pos hz 7)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : band ≤ (1+2^11)^6).trans (Nat.pow_le_pow_left hh _))
  have hv' : E.v < 1 + 2^14 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (by positivity : 0 < E.z^7*E.w^6)).trans_lt hxyz
    exact le.not_ge ((by decide +kernel : band ≤ (1+2^14)^5).trans (Nat.pow_le_pow_left hh _))
  have hz0 : 1*E.z^7 < band := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hw 6)).trans_lt hzw
  unfold scanD at ok
  have hk := walk_ok ok hz hz' hz0
  simp only [Bool.or_eq_true,Nat.ble_eq] at hk
  have h := hk.resolve_left fun h => h.elim (fun t => Nat.not_succ_le_self _ (t.trans l)) u.not_ge
  have hw0 := walk_ok h hw hw' hzw
  have hv0 := walk_ok hw0 hv hv' hxyz
  exact hv0

namespace Catalog

variable (q : Catalog)

def stop (b : ℕ) : ℕ := q.count (Nat.min 512 b)

def grows : Bool :=
  rangeOne (fun i => (q.count (i.sub 1)).ble (q.count i)) 512

theorem monotone (ok : q.grows) {a b : ℕ} (h : a ≤ b) : q.stop a ≤ q.stop b := by
  have step {i j : ℕ} (low : i ≤ j) (up : j ≤ 512) : q.count i ≤ q.count j := by
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero low]
    | succ j ih =>
      rcases low.eq_or_lt with rfl|lt
      · exact le_rfl
      have p := rangeOne_ok ok (Nat.succ_pos j) up
      exact (ih (by omega) (by omega)).trans (Nat.ble_eq.mp p)
  exact step (min_le_min_left 512 h) (min_le_left ..)

def cell (v w z : ℕ) : Bool :=
  band.ble (leastE v w z) ||
   let n := (v.mul w).mul z
   let j := squareHint n
   (Nat.ble 2 j && (n.mod (j.mul j)).beq 0) ||
     let i := q.index (twist v w z)
     (q.value i).beq (record v w z) && i.succ.ble (q.stop (q.price v w z).log2.succ)

def Slice (a b : ℕ) : Prop :=
  ∀ {e : ℕ} (E : Form e), e < band → a ≤ E.z → E.z < b → q.cell E.v E.w E.z

def run (a b : ℕ) : Bool := scanD a b q.cell

theorem verified {a b : ℕ} (ok : q.run a b) : q.Slice a b := by
  intro e E he l u
  exact scanD_ok E he l u ok

theorem merge {a b i : ℕ} (L : q.Slice a i) (R : q.Slice i b) : q.Slice a b := by
  intro e E he l u
  rcases lt_or_ge E.z i with h|h
  · exact L E he l h
  exact R E he h u

theorem covers (ok : q.Slice 0 band) (grow : q.grows)
    (E : Form e) (he : e < band) (hev : 16 ∣ e)
    {b : ℕ} (hpos : 0 < q.price E.v E.w E.z)
    (small : q.price E.v E.w E.z < 2^b) :
    ∃ i, i < q.stop b ∧ q.value i = record E.v E.w E.z := by
  have hz : E.z < band := (Nat.le_of_dvd
    (show 0 < e by
      have := E.hu
      have := E.hv
      have := E.hw
      have := E.hz
      have h := E.eq
      exact lt_of_lt_of_eq (by positivity) h)
    ((dvd_mul_left E.z (E.v*E.w)).trans E.support)).trans_lt he
  have hk := ok E he (Nat.zero_le _) hz
  have hl := (leastE_le E hev).trans_lt he
  have hs : (q.price E.v E.w E.z).log2 + 1 ≤ b := by
    by_contra! h
    exact small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
      (Nat.log2_self_le hpos.ne'))
  unfold cell at hk
  dsimp only at hk
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hk
  rcases hk with h | h | ⟨hi,hj⟩
  · exact False.elim (hl.not_ge h)
  · have hu := Nat.isUnit_iff.mp (E.sf _ (Nat.dvd_of_mod_eq_zero h.2))
    have := h.1
    omega
  exact ⟨_,hj.trans (q.monotone grow hs),hi⟩

end Catalog
end Ref939.High.W.Mid

namespace Ref939.High.W.Mid

def logSearch (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => a) fun i next a =>
    let b := a.add (Nat.shiftLeft 1 i)
    bif (Nat.shiftLeft 1 b).ble n then next b else next a

theorem logSearch_eq {n i a : ℕ} (h : 2^a ≤ n) (h' : n < 2^(a+2^i)) :
    logSearch n i a = n.log2 := by
  induction i generalizing a with
  | zero =>
    change a = _
    have hn : 0 < n := lt_of_lt_of_le (by positivity) h
    exact ((Nat.log2_eq_iff hn.ne').mpr
      ⟨h,by simpa using h'⟩).symm
  | succ i ih =>
    change (bif Nat.ble (1 <<< (a+(1 <<< i))) n then logSearch n i (a+(1 <<< i))
      else logSearch n i a) = _
    rw [Nat.shiftLeft_eq,one_mul,Nat.shiftLeft_eq,one_mul]
    rw [pow_succ] at h'
    cases he : Nat.ble (2^(a+2^i)) n
    · exact ih h (lt_of_not_ge fun hn => Bool.false_ne_true (he.symm.trans (Nat.ble_eq.mpr hn)))
    · refine ih (Nat.ble_eq.mp he) ?_
      rwa [show a+2^i+2^i=a+2^i*2 by omega]

def quickLog (n : ℕ) : ℕ :=
  bif n.beq 0 || (Nat.shiftLeft 1 512).ble n then n.log2 else logSearch n 9 0

theorem quickLog_eq (n : ℕ) : quickLog n = n.log2 := by
  unfold quickLog
  cases h : n.beq 0 || (Nat.shiftLeft 1 512).ble n
  · have hh := Bool.eq_false_iff.mp h
    simp only [ne_eq,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at hh
    have hn : n ≠ 0 := fun t => hh (Or.inl t)
    have shift_eq (b : ℕ) : (1:ℕ) <<< b = 2^b := by rw [Nat.shiftLeft_eq,one_mul]
    have hs : n < 2^512 := lt_of_not_ge fun t => hh (Or.inr (by
      change 1 <<< 512 ≤ n
      exact (shift_eq 512).trans_le t))
    exact logSearch_eq (i:=9) (a:=0) (by change 1 ≤ n; omega) hs
  · rfl

namespace Catalog
variable (q : Catalog)
variable {e a b i : ℕ}

def quickCell (v w z : ℕ) : Bool :=
  band.ble (leastE v w z) ||
   let n := (v.mul w).mul z
   let j := squareHint n
   (Nat.ble 2 j && (n.mod (j.mul j)).beq 0) ||
     let i := q.index (twist v w z)
     (q.value i).beq (record v w z) && i.succ.ble (q.stop (quickLog (q.price v w z)).succ)

theorem quickCell_eq (v w z : ℕ) : q.quickCell v w z = q.cell v w z := by
  unfold quickCell cell
  simp only [quickLog_eq]

def key (w z : ℕ) := z.mul 4096 |>.add w

def zone (a b : ℕ) : Bool :=
  walk band 7 1 (fun z =>
    let base := z.mul 4096
    (base.add 2049).ble a || b.ble base.succ ||
    walk band 6 (z.pow 7) (fun w =>
      let d := w.mul z
      let j := squareHint d
      (key w z).succ.ble a || b.ble (key w z) ||
      (Nat.ble 2 j && (d.mod (j.mul j)).beq 0) ||
      walk band 5 ((z.pow 7).mul (w.pow 6)) (fun v => q.quickCell v w z) 14 1) 11 1) 10 1

def Portion (a b : ℕ) : Prop :=
  ∀ {e : ℕ} (E : Form e), e < band → a ≤ key E.w E.z → key E.w E.z < b → q.cell E.v E.w E.z

private theorem limits (E : Form e) (he : e < band) :
    E.z < 1+2^10 ∧ E.w < 1+2^11 ∧ E.v < 1+2^14 ∧
    1*E.z^7 < band ∧ E.z^7*E.w^6 < band ∧ E.z^7*E.w^6*E.v^5 < band := by
  have hv := E.hv
  have hw := E.hw
  have hz := E.hz
  have hxyz : E.z^7*E.w^6*E.v^5 < band := (coefficient_le E).trans_lt he
  have hzw := (Nat.le_mul_of_pos_right _ (pow_pos hv 5)).trans_lt hxyz
  have hz' : E.z < 1 + 2^10 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_right _ (pow_pos hw 6)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : band ≤ (1+2^10)^7).trans (Nat.pow_le_pow_left hh _))
  have hw' : E.w < 1 + 2^11 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (pow_pos hz 7)).trans_lt hzw
    exact le.not_ge ((by decide +kernel : band ≤ (1+2^11)^6).trans (Nat.pow_le_pow_left hh _))
  have hv' : E.v < 1 + 2^14 := by
    by_contra! hh
    have le := (Nat.le_mul_of_pos_left _ (by positivity : 0 < E.z^7*E.w^6)).trans_lt hxyz
    exact le.not_ge ((by decide +kernel : band ≤ (1+2^14)^5).trans (Nat.pow_le_pow_left hh _))
  have hz0 : 1*E.z^7 < band := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hw 6)).trans_lt hzw
  exact ⟨hz',hw',hv',hz0,hzw,hxyz⟩

theorem verifyPortion (ok : q.zone a b) : q.Portion a b := by
  intro e E he lo hi
  obtain ⟨hz,hw,hv,hz0,hzw,hxyz⟩ := limits E he
  have low : a ≤ E.z*4096+E.w := lo
  have high : E.z*4096+E.w < b := hi
  have hw0 := E.hw
  unfold zone at ok
  have hk := walk_ok ok E.hz hz hz0
  dsimp only at hk
  simp only [Bool.or_eq_true,Nat.ble_eq] at hk
  have hf := hk.resolve_left (by
    change ¬ (E.z*4096 + 2049 ≤ a ∨ b ≤ E.z*4096+1)
    omega)
  have ht := walk_ok hf E.hw hw hzw
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ht
  have hy := ht.resolve_left (by
    rintro ((h|h)|⟨h1,h2⟩)
    · exact Nat.not_succ_le_self _ (h.trans lo)
    · exact hi.not_ge h
    · have sf : Squarefree (E.w*E.z) := E.sf.squarefree_of_dvd
        (mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _))
      have hu := Nat.isUnit_iff.mp (sf _ (Nat.dvd_of_mod_eq_zero h2))
      omega)
  have res := walk_ok hy E.hv hv hxyz
  rwa [quickCell_eq] at res

theorem joinPortion (L : q.Portion a i) (R : q.Portion i b) : q.Portion a b := by
  intro e E he l u
  rcases lt_or_ge (key E.w E.z) i with h|h
  · exact L E he l h
  exact R E he h u

theorem totalPortion (run : q.Portion 0 band) : q.Slice 0 band := by
  intro e E he _ _
  obtain ⟨hz,hw,_⟩ := limits E he
  apply run E he (Nat.zero_le _)
  change E.z*4096+E.w < 2^66
  omega

end Catalog
end Ref939.High.W.Mid

namespace Ref939.High.W.Mid

def cost2New (v w z : ℕ) : ℕ :=
  bif (v.mod 2).beq 0 then 17 else
  bif (w.mod 2).beq 0 then 35 else
  bif (z.mod 2).beq 0 then 31 else 22


def price2 (v w z : ℕ) : ℕ :=
  (cost v w z).shiftLeft ((cost3 v w z).add (cost2New v w z))

theorem weightENew_ge (v w z cost extra : ℕ) :
    cost.shiftLeft (extra.add (bif (v.mod 2).beq 0 then 0 else
      bif (w.mod 2).beq 0 then 35 else bif (z.mod 2).beq 0 then 22 else 21)) ≤
    cost.shiftLeft (extra.add (cost2New v w z)) := by
  change cost <<< (extra + _) ≤ cost <<< (extra + cost2New v w z)
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.add_le_add_left
  unfold cost2New
  cases (v.mod 2).beq 0 <;> cases (w.mod 2).beq 0 <;> cases (z.mod 2).beq 0 <;> decide


end Ref939.High.W.Mid

namespace Ref939.High.W.Mid

variable {C T D E t r k p b u S R z m : ℕ}

def sumReject (C D E r k : ℕ) : Bool :=
  let a := (D.mul (r.pow 4)).add (E.mul (k.pow 4))
  cap.ble a || !(a.mod C).beq 0 ||
    let n := a.div C
    !(n.mod 16).ble 1 || !(n.mod 5).ble 1 ||
      !((rootAt n 19 0).pow 4).beq n

theorem sumReject_ok (h : Case C T D E t r k) (ok : sumReject C D E r k) : False := by
  have hw : t < 0+2^19 := (under_top h.hc h.lt).trans_lt (by decide)
  have hh := rootAt_ok (by omega : 0 ≤ t) hw
  change (Nat.ble cap (D*r^4+E*k^4) || !(Nat.beq ((D*r^4+E*k^4) % C) 0) ||
      let n := (D*r^4+E*k^4)/C
      !(Nat.ble (n % 16) 1) || !(Nat.ble (n % 5) 1) ||
        !(Nat.beq ((rootAt n 19 0)^4) n)) = true at ok
  rw [h.eq,Nat.mul_div_cancel_left _ h.hc,Nat.mul_mod_right] at ok
  simp [Nat.ble_eq.mpr (mod16_pow t),Nat.ble_eq.mpr (mod5_pow t),Nat.ble_eq,h.lt.not_ge,hh] at ok

def sumGrid (g : Ref939.High.Grid) (C D E m u R S : ℕ) : Bool :=
  g.good m u &&
  rangeOne (fun i => rangeOne (fun j =>
    let r := ((g.d.mul i).add (g.b.mul j)).sub (g.d.mul (g.offset m S))
    let k := ((g.a.mul j).add (g.c.mul (g.offset m S))).sub (g.c.mul i)
    sumReject C D E r k) (W.Grid.width g m R S)) (W.Grid.height g m R S)

theorem sumGrid_ok (g : Ref939.High.Grid) (h : Case C T D E t r k) (hm : 0 < m)
    (hr : r ≤ R) (hk : k ≤ S) (hu : r ≡ u*k [MOD m]) (ok : sumGrid g C D E m u R S) :
    False := by
  unfold sumGrid at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨i,j,h1,h2,h3,h4,he,hf⟩ := W.Grid.coordinates g hm ok.1 h.hr hr h.hk hk hu
  have hi := rangeOne_ok ok.2 h1 h2
  have hj := rangeOne_ok hi h3 h4
  change sumReject C D E (g.d*i+g.b*j-g.d*g.offset m S)
    (g.a*j+g.c*g.offset m S-g.c*i) = true at hj
  rw [he,hf] at hj
  exact sumReject_ok h hj

private theorem negative_ratio (h : Case C T D E t r k) (hm : m ∣ C) (mp : 0 < m) :
    ∃ z, r ≡ z*k [MOD m] ∧ D*z^4 ≡ m-E % m [MOD m] := by
  have hc : m.Coprime k := h.swap.cop_sum.symm.of_dvd (dvd_mul_of_dvd_left hm _)
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _)
  let i := (k⁻¹ : ZMod m).val
  have hi : i*k ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    exact ZMod.val_inv_mul hc.symm
  have hz : r ≡ r*i*k [MOD m] := by
    rw [mul_assoc]
    simpa using (hi.mul_left r).symm
  refine ⟨r*i,hz,?_⟩
  apply Nat.ModEq.cancel_right_of_coprime (hc.pow_right 4).gcd_eq_one
  rw [mul_assoc,← mul_pow]
  refine ((hz.pow 4).symm.mul_left _).trans ?_
  apply Nat.ModEq.add_right_cancel' (E*k^4)
  rw [h.eq,← add_mul]
  refine (dvd_mul_of_dvd_left hm (t^4)).modEq_zero_nat.trans ?_
  refine Nat.ModEq.symm (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ?_ _))
  have hu : m-E % m + E % m = m := Nat.sub_add_cancel (Nat.mod_lt _ mp).le
  rw [← Nat.modEq_zero_iff_dvd]
  exact (((Nat.mod_modEq E m).symm.add_left _).trans
    (hu.symm ▸ (dvd_refl m).modEq_zero_nat))

def shortSum (v : Short) (C D E p b u R S : ℕ) : Bool :=
  let m := p.pow b
  ((D.mul (u.pow 4)).mod m).beq ((m.sub (E.mod m)).mod m) &&
  ((Nat.mul 4 (u.pow 3)).gcd p).beq 1 &&
  sumGrid (v.grid m u) C D E m u R S

theorem shortSum_ok {v : Short} (h : Case C T D E t r k)
    (hp : 0 < p) (hd : p^b ∣ C) (hr : r ≤ R) (hk : k ≤ S)
    (hz : r ≡ z*k [MOD p^b]) (hu : D*z^4 ≡ p^b-E % (p^b) [MOD p^b])
    (he : z ≡ u [MOD p]) (ok : shortSum v C D E p b u R S) : False := by
  change ((Nat.beq (D*u^4 % p^b) ((p^b-E % (p^b)) % p^b) && Nat.beq (Nat.gcd (4*u^3) p) 1) &&
    sumGrid (v.grid (p^b) u) C D E (p^b) u R S) = true at ok
  simp only [Bool.and_eq_true,Nat.beq_eq] at ok
  have hu' : D*u^4 ≡ p^b-E % (p^b) [MOD p^b] := ok.1.1
  have hx := Nat.ModEq.cancel_left_of_coprime (h.copDC.of_dvd_right hd).symm.gcd_eq_one
    (hu.trans hu'.symm)
  have hf := lift_four ok.1.2 he hx
  exact sumGrid_ok _ h (by positivity) hr hk (hz.trans (hf.mul_right _)) ok.2

structure Negative where
  p : ℕ
  b : ℕ
  R : ℕ
  S : ℕ
  roots : Double

def Negative.test (a : Negative) (C T D E : ℕ) : Bool :=
  let m := a.p.pow a.b
  let upper := (C.mul (T.pow 4)).succ
  isPrime a.p && (a.p.mod 4).beq 3 && Nat.ble 1 a.b && (C.mod m).beq 0 &&
    upper.ble (D.mul (a.R.succ.pow 4)) && upper.ble (E.mul (a.S.succ.pow 4)) &&
    a.roots.root.ble m &&
    shortSum a.roots.plus C D E a.p a.b a.roots.root a.R a.S &&
    shortSum a.roots.minus C D E a.p a.b (m.sub a.roots.root) a.R a.S

private theorem root_upper {a b A n : ℕ}
    (l : a*b^4 ≤ n) (u : n+1 ≤ a*(A+1)^4) : b ≤ A := by
  by_contra! h
  exact Nat.not_succ_le_self _ (u.trans ((Nat.mul_le_mul_left a
    (Nat.pow_le_pow_left h 4)).trans l))

theorem Negative.no_hit {a : Negative} (h : Case C T D E t r k)
    (ok : a.test C T D E) : False := by
  rcases a with ⟨p,b,R,S,f⟩
  change ((((((((isPrime p && Nat.beq (p % 4) 3) && Nat.ble 1 b) && Nat.beq (C % (p^b)) 0) &&
    Nat.ble (C*T^4+1) (D*(R+1)^4)) && Nat.ble (C*T^4+1) (E*(S+1)^4)) &&
    Nat.ble f.root (p^b)) && shortSum f.plus C D E p b f.root R S) &&
    shortSum f.minus C D E p b (p^b-f.root) R S) = true at ok
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := ok
  have hp := isPrime_ok h0
  have hm := Nat.dvd_of_mod_eq_zero h3
  have ub := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.ub 4)
  rw [← h.eq] at ub
  have hr := root_upper ((Nat.le_add_right ..).trans ub) h4
  have hk := root_upper ((Nat.le_add_left ..).trans ub) h5
  obtain ⟨z,hz,hu⟩ := negative_ratio h hm (pow_pos hp.pos b)
  have aux := h7
  unfold shortSum at aux
  simp only [Bool.and_eq_true,Nat.beq_eq] at aux
  have hf : D*f.root^4 ≡ p^b-E % (p^b) [MOD p^b] := aux.1.1
  have hx := Nat.ModEq.cancel_left_of_coprime (h.copDC.of_dvd_right hm).symm.gcd_eq_one
    (hu.trans hf.symm)
  have ht : p ∣ p^b := dvd_pow_self p (by omega)
  rcases signs (w:=0) hp ht h6 (Nat.ModEq.of_dvd ht hx) (Or.inl h1) with he|hh
  · rcases he with he|he
    · exact shortSum_ok h hp.pos hm hr hk hz hu he h7
    · exact shortSum_ok h hp.pos hm hr hk hz hu he h8
  · exact hh.1 h1

end Ref939.High.W.Mid

namespace Ref939.High.W.Mid

private def badClasses (p a b C D E : ℕ) : Bool :=
  let w := exp4 p
  ((D.pow w).mod p).beq ((a.mul (C.pow w)).mod p) &&
  ((E.pow w).mod p).beq ((b.mul (C.pow w)).mod p)

def extraTest (C D E : ℕ) : Bool :=
  badClasses 5 2 2 C D E || badClasses 5 3 4 C D E ||
  badClasses 5 4 3 C D E || badClasses 5 4 4 C D E ||
  badClasses 13 8 8 C D E || badClasses 13 12 5 C D E ||
  badClasses 13 5 12 C D E || badClasses 29 28 28 C D E

/-- Compare the residue classes of the nonzero terms after raising to
    (p-1)/4. The comparison of the two summands includes the case when
    the right hand side vanishes modulo p. -/
private abbrev blocked (p a b : ℕ) : Prop :=
  ∀ i j : Fin p,
    (i.val % p = 0 ∧ j.val % p = 0) ∨
    (i.val % p ≠ 0 ∧ j.val % p ≠ 0 ∧
      b * i.val ^ exp4 p % p ≠ a * j.val ^ exp4 p % p) ∨
    ((i.val+j.val) % p ≠ 0 ∧
      ((i.val % p ≠ 0 ∧ i.val ^ exp4 p % p ≠ a * (i.val+j.val) ^ exp4 p % p) ∨
       (j.val % p ≠ 0 ∧ j.val ^ exp4 p % p ≠ b * (i.val+j.val) ^ exp4 p % p)))

private theorem seen {p x D r : ℕ} (hp : p.Prime) (hx : x ≡ D*r^4 [MOD p])
    (hn : x % p ≠ 0) : x ^ exp4 p ≡ D ^ exp4 p [MOD p] := by
  have hr : r.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    apply hn
    exact (show x % p = (D*r^4) % p from hx).trans
      (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow d (by decide : 4 ≠ 0)) D))
  have h := hx.pow (exp4 p)
  rw [mul_pow] at h
  simpa only [mul_one] using h.trans ((fermat_four hp hr).mul_left _)

private theorem badClasses_ok {C T D E t r k p a b : ℕ}
    (h : Case C T D E t r k) (hp : p.Prime) (cert : blocked p a b)
    (ok : badClasses p a b C D E) : False := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  have hd : D ^ exp4 p ≡ a * C ^ exp4 p [MOD p] := Nat.beq_eq.mp left
  have he : E ^ exp4 p ≡ b * C ^ exp4 p [MOD p] := Nat.beq_eq.mp right
  let i : Fin p := ⟨(D*r^4) % p,Nat.mod_lt _ hp.pos⟩
  let j : Fin p := ⟨(E*k^4) % p,Nat.mod_lt _ hp.pos⟩
  have hi : i.val ≡ D*r^4 [MOD p] := Nat.mod_modEq _ _
  have hj : j.val ≡ E*k^4 [MOD p] := Nat.mod_modEq _ _
  have hk : i.val+j.val ≡ C*t^4 [MOD p] := by rw [← h.eq]; exact hi.add hj
  rcases cert i j with ⟨x,y⟩|⟨x,y,n⟩|⟨z,xy⟩
  · have d : p ∣ D*r^4 := Nat.dvd_of_mod_eq_zero ((show i.val % p=(D*r^4) % p from hi).symm.trans x)
    have e : p ∣ E*k^4 := Nat.dvd_of_mod_eq_zero ((show j.val % p=(E*k^4) % p from hj).symm.trans y)
    have q := Nat.dvd_gcd d e
    rw [h.cop.gcd_eq_one] at q
    exact hp.ne_one (Nat.eq_one_of_dvd_one q)
  · have f := ((seen hp hi x).trans hd).mul_left b
    have g := ((seen hp hj y).trans he).mul_left a
    rw [mul_left_comm b a] at f
    exact n (f.trans g.symm)
  · have u := seen hp hk z
    rcases xy with ⟨x,n⟩|⟨y,n⟩
    · exact n (((seen hp hi x).trans hd).trans (u.mul_left a).symm)
    · exact n (((seen hp hj y).trans he).trans (u.mul_left b).symm)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem extraTest_ok {C T D E t r k : ℕ} (h : Case C T D E t r k)
    (ok : extraTest C D E) : False := by
  simp only [extraTest,Bool.or_eq_true] at ok
  rcases ok with ((((((u|u)|u)|u)|u)|u)|u)|u
  all_goals
    refine badClasses_ok h ?_ ?_ u
    · decide
    · decide +kernel

end Ref939.High.W.Mid

namespace Ref939.High.W.Mid

structure Project where
  l : Window
  q : Catalog
  neg : ℕ → Negative

namespace Project

variable (p : Project)
variable {x e t D E r k a b c d i : ℕ}

def trial (D E : ℕ) : Bool :=
  !((D.gcd E).beq 1) ||
    let i := p.l.code D E
    let j := i.div 8
    bif (i.mod 8).beq 4 then obstruction p.l.C D (j.sub (E.mod j)) j else
    bif (i.mod 8).beq 2 then obstruction D p.l.C E j else
    bif (i.mod 8).beq 3 then obstruction E p.l.C D j else
    bif (i.mod 8).beq 6 then extraTest p.l.C D E else
    bif (i.mod 8).beq 0 then (p.l.data j).test p.l.C p.l.T D E else
    bif (i.mod 8).beq 1 then (p.l.data j).test p.l.C p.l.T E D else
    (p.neg j).test p.l.C p.l.T D E

theorem trial_ok (h : Case p.l.C p.l.T D E t r k) (ok : p.trial D E) : False := by
  unfold trial at ok
  rw [h.copDE.gcd_eq_one,Nat.beq_refl,Bool.not_true,Bool.false_or] at ok
  dsimp only at ok
  let i := p.l.code D E
  let j := i.div 8
  cases cond4 : (i.mod 8).beq 4 with
  | true =>
    rw [cond4] at ok
    exact h.no_negative (p:=j) ok
  | false =>
    rw [cond4,Bool.cond_false] at ok
    cases cond2 : (i.mod 8).beq 2 with
    | true =>
      rw [cond2] at ok
      exact h.no_residue (p:=j) ok
    | false =>
      rw [cond2,Bool.cond_false] at ok
      cases cond3 : (i.mod 8).beq 3 with
      | true =>
        rw [cond3] at ok
        exact h.swap.no_residue (p:=j) ok
      | false =>
        rw [cond3,Bool.cond_false] at ok
        cases cond6 : (i.mod 8).beq 6 with
        | true =>
          rw [cond6] at ok
          exact extraTest_ok h ok
        | false =>
          rw [cond6,Bool.cond_false] at ok
          cases cond0 : (i.mod 8).beq 0 with
          | true =>
            rw [cond0] at ok
            exact Lift.no_hit (a:=p.l.data j) h ok
          | false =>
            rw [cond0,Bool.cond_false] at ok
            cases cond1 : (i.mod 8).beq 1 with
            | true =>
              rw [cond1] at ok
              exact Lift.no_hit (a:=p.l.data j) h.swap ok
            | false =>
              rw [cond1,Bool.cond_false] at ok
              exact Negative.no_hit (a:=p.neg j) h ok

structure Candidate (x e t : ℕ) (X : Form x) (Y : Form e) : Prop where
  h : Case p.l.C p.l.T (twist X.v X.w X.z) (twist Y.v Y.w Y.z) t X.u Y.u
  hx : x < band
  he : e < band
  ho : ¬ 2 ∣ x
  xok : p.l.oddMiss X.v X.w X.z = false
  hm : twist X.v X.w X.z % 16 = p.l.C % 16
  ns : p.l.nsq → 1 < Y.v*Y.z
  sq : 1 < X.v*X.z ∨ 1 < Y.v*Y.z

def test (sx : Bool) (D n : ℕ) : Bool :=
  let E := n.div 2
  (sx && (n.mod 2).beq 1) || !((E.gcd p.l.C).beq 1) || p.trial D E

theorem test_ok (X : Form x) (Y : Form e) (g : p.Candidate x e t X Y)
    (ok : p.test (p.l.nsq || (X.v.mul X.z).ble 1) (twist X.v X.w X.z) (record Y.v Y.w Y.z)) :
    False := by
  let m := twist Y.v Y.w Y.z
  have hd : record Y.v Y.w Y.z / 2 = m := by
    unfold record
    cases h : (Y.v.mul Y.z).ble 1
    · change (m*2+0)/2=m
      omega
    · change (m*2+1)/2=m
      omega
  have hq : record Y.v Y.w Y.z % 2 = 1 → Y.v*Y.z ≤ 1 := by
    unfold record
    cases h : (Y.v.mul Y.z).ble 1
    · change (m*2+0) % 2=1 → _
      omega
    · exact fun _ => Nat.ble_eq.mp h
  change (((p.l.nsq || Nat.ble (X.v*X.z) 1) && Nat.beq (record Y.v Y.w Y.z % 2) 1) ||
    !(Nat.beq ((record Y.v Y.w Y.z/2).gcd p.l.C) 1) ||
    p.trial (twist X.v X.w X.z) (record Y.v Y.w Y.z/2)) = true at ok
  have hc : m.gcd p.l.C=1 := g.h.swap.copDC.gcd_eq_one
  rw [hd,hc,Nat.beq_refl,Bool.not_true,Bool.or_false] at ok
  rw [Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  rcases ok with ⟨a,b⟩|h
  · rcases a with h|h
    · exact (g.ns h).not_ge (hq b)
    · exact (g.sq.resolve_left (not_lt.mpr h)).not_ge (hq b)
  · exact p.trial_ok g.h h

def Tile (a b c d : ℕ) : Prop :=
  ∀ {x e t : ℕ} (X : Form x) (Y : Form e), p.Candidate x e t X Y →
    a ≤ weightX X.v X.w X.z → weightX X.v X.w X.z < b →
    ∀ i, c ≤ i → i < d → i < p.q.stop (p.l.row (weightX X.v X.w X.z).log2) →
      p.q.value i = record Y.v Y.w Y.z → False

def run (a b c d : ℕ) : Bool :=
  scanX b p.l.C fun v w z =>
    p.l.oddMiss v w z || band.ble (twist v w z) ||
      let f := weightX v w z
      f.succ.ble a || b.ble f ||
        let size := (Nat.min d (p.q.stop (p.l.row (quickLog f)))).sub c
        rangeOne (fun j =>
          p.test (p.l.nsq || (v.mul z).ble 1) (twist v w z)
            (p.q.value ((j.sub 1).add c))) size

theorem verified (ok : p.run a b c d) : p.Tile a b c d := by
  intro x e t X Y g xl xh i il iu im eq
  have low := (coefficient_le X).trans_lt g.hx
  have capx := g.hx.trans_le (by decide +kernel : band ≤ cap)
  unfold run at ok
  have hit := scanX_ok X capx g.ho g.hm ok ((cost_le_x ..).trans_lt xh)
  rw [g.xok,Bool.false_or,Bool.or_eq_true,Nat.ble_eq] at hit
  have hi := hit.resolve_left low.not_ge
  dsimp only at hi
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at hi
  have hs := hi.resolve_left fun z => z.elim (fun q => Nat.not_succ_le_self _ (q.trans xl)) xh.not_ge
  rw [quickLog_eq] at hs
  have hu : i+1-c ≤ min d (p.q.stop (p.l.row (weightX X.v X.w X.z).log2)) - c :=
    Nat.sub_le_sub_right (le_min iu im) c
  have hj := rangeOne_ok hs (show 0 < i+1-c by omega) hu
  rw [show ((i+1-c).sub 1).add c = i by change i+1-c-1+c=i; omega,eq] at hj
  exact p.test_ok X Y g hj

theorem mergeX (L : p.Tile a i c d) (R : p.Tile i b c d) : p.Tile a b c d := by
  intro x e t X Y g l h j u v hm eq
  rcases lt_or_ge (weightX X.v X.w X.z) i with hi|hi
  · exact L X Y g l hi j u v hm eq
  exact R X Y g hi h j u v hm eq

theorem mergeE (L : p.Tile a b c i) (R : p.Tile a b i d) : p.Tile a b c d := by
  intro x e t X Y g l h j u v hm eq
  rcases lt_or_ge j i with hi|hi
  · exact L X Y g l h j u hi hm eq
  exact R X Y g l h j hi v hm eq

def Passed : Prop := p.Tile 0 (2^p.l.L) 0 (p.q.stop 512)

theorem exclude (cov : p.q.Slice 0 band) (grow : p.q.grows) (run : p.Passed)
    (X : Form x) (Y : Form e) (g : p.Candidate x e t X Y)
    (hev : 16 ∣ e) (pos : 0 < p.q.price Y.v Y.w Y.z)
    (smallX : weightX X.v X.w X.z < 2^p.l.L)
    (smallE : p.q.price Y.v Y.w Y.z < 2^p.l.row (weightX X.v X.w X.z).log2) : False := by
  obtain ⟨i,hi,he⟩ := p.q.covers cov grow Y g.he hev pos smallE
  have top (n : ℕ) : p.q.stop n ≤ p.q.stop 512 := by
    have h : p.q.stop n = p.q.stop (min 512 n) := by
      change p.q.count (min 512 n) = p.q.count (min 512 (min 512 n))
      rw [min_eq_right (min_le_left 512 n)]
    exact h.trans_le (p.q.monotone grow (min_le_left ..))
  exact run X Y g (Nat.zero_le _) smallX i (Nat.zero_le _) (hi.trans_le (top _)) hi he

end Project
end Ref939.High.W.Mid

namespace Ref939.High.W.Mid

variable {t r k z u : ℕ}

private def guardGrid (g : Ref939.High.Grid) (u : ℕ) : Bool :=
  g.good 16807 u &&
  rangeOne (fun i => rangeOne (fun j =>
    let t := ((g.d.mul i).add (g.b.mul j)).sub (g.d.mul (g.offset 16807 5542))
    let k := ((g.a.mul j).add (g.c.mul (g.offset 16807 5542))).sub (g.c.mul i)
    !((k.gcd 371293).beq 1) || reject 371293 1075648 78125 t k)
    (W.Grid.width g 16807 3754 5542)) (W.Grid.height g 16807 3754 5542)

private theorem guardedPoint (g : Ref939.High.Grid)
    (h : Case 371293 3754 1075648 78125 t r k) (hk : k ≤ 5542)
    (hz : t ≡ z*k [MOD 7^5]) (hu : 371293*z^4 ≡ 78125 [MOD 7^5])
    (he : z ≡ u [MOD 7]) (hroot : 371293*u^4 ≡ 78125 [MOD 7^5])
    (hg : Nat.gcd (4*u^3) 7 = 1) (ok : guardGrid g u) : False := by
  have hd : 7^5 ∣ (1075648:ℕ) := by decide +kernel
  have hx := Nat.ModEq.cancel_left_of_coprime (h.copDC.of_dvd_left hd).gcd_eq_one
    (hu.trans hroot.symm)
  have hl : t ≡ u*k [MOD 16807] := hz.trans ((lift_four hg he hx).mul_right _)
  unfold guardGrid at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨i,j,h1,h2,h3,h4,h5,h6⟩ :=
    W.Grid.coordinates g (by decide : 0 < (16807:ℕ)) ok.1 h.ht h.ub h.hk hk hl
  have hi := rangeOne_ok ok.2 h1 h2
  have hj := rangeOne_ok hi h3 h4
  let a := g.d*i+g.b*j-g.d*g.offset 16807 5542
  let b := g.a*j+g.c*g.offset 16807 5542-g.c*i
  change (!(Nat.beq (Nat.gcd b 371293) 1) || reject 371293 1075648 78125 a b) = true at hj
  have cp : k.Coprime 371293 := h.swap.cop_sum.of_dvd
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _) (dvd_mul_right ..)
  rw [show a=t from h5,show b=k from h6,cp.gcd_eq_one,Nat.beq_refl,
      Bool.not_true,Bool.false_or] at hj
  exact reject_ok h.hd h.hr h.lt h.eq hj

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
private theorem excludeMixed (h : Case 371293 3754 1075648 78125 t r k) : False := by
  have upper := Nat.mul_le_mul_left 371293 (Nat.pow_le_pow_left h.ub 4)
  rw [← h.eq] at upper
  have hk : k ≤ 5542 := by
    by_contra! hh
    have x := (Nat.mul_le_mul_left 78125 (Nat.pow_le_pow_left hh 4)).trans
      ((Nat.le_add_left ..).trans upper)
    exact (by decide +kernel : ¬ (78125:ℕ)*5543^4 ≤ 371293*3754^4) x
  have hd : (7:ℕ)^5 ∣ 1075648 := by decide +kernel
  obtain ⟨z,hz,hu⟩ := scale_ratio hd h.cop h.eq
  have h₁ : 371293*6893^4 ≡ 78125 [MOD 7^5] := by decide +kernel
  have hx := Nat.ModEq.cancel_left_of_coprime (h.copDC.of_dvd_left hd).gcd_eq_one
    (hu.trans h₁.symm)
  have hv : (7:ℕ) ∣ 7^5 := by decide +kernel
  rcases signs (w:=0) (by decide : Nat.Prime 7) hv (by decide : (6893:ℕ) ≤ 7^5)
      (Nat.ModEq.of_dvd hv hx) (Or.inl rfl) with he|hh
  · rcases he with ha|hb
    · exact guardedPoint ((⟨178,39⟩ : Short).grid 16807 6893) h hk hz hu ha h₁
        (by decide +kernel) (by decide +kernel)
    · exact guardedPoint ((⟨39,178⟩ : Short).grid 16807 9914) h hk hz hu hb
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hh.1 rfl

namespace Project

variable (p : Project)
variable {x e a b c d : ℕ}

def guardedTest (sx : Bool) (D n : ℕ) : Bool :=
  (p.l.C.beq 371293 && p.l.T.beq 3754 && D.beq 78125 && (n.div 2).beq 1075648) ||
  p.test sx D n

theorem guardedTest_ok (X : Form x) (Y : Form e) (g : p.Candidate x e t X Y)
    (ok : p.guardedTest (p.l.nsq || (X.v.mul X.z).ble 1) (twist X.v X.w X.z)
      (record Y.v Y.w Y.z)) : False := by
  rw [guardedTest,Bool.or_eq_true] at ok
  rcases ok with hk|hk
  · simp only [Bool.and_eq_true,Nat.beq_eq] at hk
    obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hk
    have hd : record Y.v Y.w Y.z / 2 = twist Y.v Y.w Y.z := by
      let m := twist Y.v Y.w Y.z
      unfold record
      cases h : (Y.v.mul Y.z).ble 1
      · change (m*2+0)/2=m
        omega
      · change (m*2+1)/2=m
        omega
    have H := g.h.swap
    rw [h₀,h₁,h₂,hd.symm.trans h₃] at H
    exact excludeMixed H
  exact p.test_ok X Y g hk

def guardedRun (a b c d : ℕ) : Bool :=
  scanX b p.l.C fun v w z =>
    p.l.oddMiss v w z || band.ble (twist v w z) ||
      let f := weightX v w z
      f.succ.ble a || b.ble f ||
        let size := (Nat.min d (p.q.stop (p.l.row (quickLog f)))).sub c
        rangeOne (fun j =>
          p.guardedTest (p.l.nsq || (v.mul z).ble 1) (twist v w z)
            (p.q.value ((j.sub 1).add c))) size

theorem guardedVerified (ok : p.guardedRun a b c d) : p.Tile a b c d := by
  intro x e t X Y g xl xh i il iu im eq
  have low := (coefficient_le X).trans_lt g.hx
  have capx := g.hx.trans_le (by decide +kernel : band ≤ cap)
  unfold guardedRun at ok
  have hit := scanX_ok X capx g.ho g.hm ok ((cost_le_x ..).trans_lt xh)
  rw [g.xok,Bool.false_or,Bool.or_eq_true,Nat.ble_eq] at hit
  have hi := hit.resolve_left low.not_ge
  dsimp only at hi
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at hi
  have hs := hi.resolve_left fun z => z.elim (fun q => Nat.not_succ_le_self _ (q.trans xl)) xh.not_ge
  rw [quickLog_eq] at hs
  have hu : i+1-c ≤ min d (p.q.stop (p.l.row (weightX X.v X.w X.z).log2)) - c :=
    Nat.sub_le_sub_right (le_min iu im) c
  have hj := rangeOne_ok hs (show 0 < i+1-c by omega) hu
  rw [show ((i+1-c).sub 1).add c = i by change i+1-c-1+c=i; omega,eq] at hj
  exact p.guardedTest_ok X Y g hj

end Project
end Ref939.High.W.Mid

namespace Ref939.High.W.Mid.MENew

def count (i : ℕ) : ℕ :=
  (((Nat.lor (Nat.lor 0x94011c0220041007e00f001d0039006a00d0019002e005a00a80140026004c009001200220042008000f001e0036006800c8017002c0054009801300260048009001000200040006800c00160028005000a001400280048009001200240038007000e001c0038006000c00180030006000c001400280040008001000200040008000c00180030006000c00180030006000c0018003000400080010002000400080010002000400080010002000400080008001000200040008001000200040008001000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Nat.shiftLeft 0xb485c8d5d14a21dc424281bcfd61ef53c8c7648e7c9c5a37706c78d4299f632d6639cc3597ed2efa5c40b5696412bba5610a9414c328684e8898d129f243e46a089b90aa1fec3d2474f0e0f1ad4336c62a0bc716962b3852b09e912f6246045d08520ff61eac3a807000d6c19a831305dd0b40158829484ef097c1224229842b07f20f341d3837b06ac0cc818582ee059c0ac414d827c04c00924117021403fc078c0e881bc035a06700c4017702ce055c0a5013d025c048408a010b01fe03c807380dd01aa033406280bd016a02b8052009c012e0240045008500fa01ec03b007000d8019c031006000b40158029804e 1920)) (Nat.shiftLeft (Nat.lor 0x54ae4f5c16b6f56b3ad2359bab245621abef5742ad15578aa93546ea7b54c3a91f517aa13d3f7a7654dce9a2530fa5a34a6292dd211a39545ee89c50dea12941027fb4faa9ed73c5a76bce819c6b378e6cb4d4499e7326262b4c0497732d8e588cab794b728124dbc95e921722de422c7ce8ecd1bda34546038b21147e24dc42487710ce6161c237838304fa068405b7fa0fd4df6abe527bacf589e723c6c77c6eda1d763a6773f8e5fdc7f387f6ff0ddf9b7c36766bead5b5a6fb4596762cc7994a320462fcc389823afb65e48ba7570c2d8e59feb1c55f6ab5e55aca96d4eda96751faa211409a7714da098e52c724f (Nat.shiftLeft 0x5b72b6e56dcadb95b72b6e56dcadb95b72b6e56dcadb8db71b6e36dc6db8db70b6e16dc2db7db6fb6df6dbedb75b6db6db6db6db65b6bb6d76daedb55b6ab6d36da6db45b67b6cb6d92db15b62b6c36d7edaf5b5db6b76d66daadb54b6a76d46da85b4fb6956d2ada35b45b6876cfed9edb3cb6716cdad9a5b32b6616cb6d945b23b6416c66d8b5b0fb60f6c0ed7f5afab5e76ba2d705adbb5ad6b46d655ac3b5736ab6d525a9ab5176a06d3cda71b4cf6986d2b5a43b46d6892d0b5a07b3ed679acea59c2b35f6676cc5d982b2dd6566ca2d930b22763f2c7258d0b16d625ac405861b09160aec0257deaf7b5e72bbad7 1924)) 3844)) : ℕ).shiftRight (i.mul 15)).mod 32768
def offset (i : ℕ) : ℕ :=
  (((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x4000005010b00000002000e0001010e00050e0301000202090001000005010a0000000e00010002000508030a000d0002070d08020100070000000900000b02000000010203060005090402030200000000000000000d000001040001030100020000060002080001000c02000200000000000500000000010203000000010d00000001060b0001010203000001000a050300000100000700050000050001000202000802000300020a0302010200020201000d000500000001020100000403000c190c00010209000001020100020100010b000000010402010000000800010606020200010100000300010006000205000b0302000d00010300020001110101050108050000000300011000020000000100040003030006000206020e020005020101020000000406020300040306010300000103070400050104070302000000000004000200000104000000080201010101000106020005020005000108000000100203010508000a07 (Nat.shiftLeft 0x50000000000010300010c01000600050002010014000606010500000701120009000000000001000003030001010205000100090f000206050300080100010001020b0a000200020000000f00010103020000000600040604010f0100040300020100000400040100020000000002000101060003010100080305000b04000001000200020029000003000200000007000004010c05031400010000080000000000000100030200000806010000030007000000010203040a000100010005060202000101000200010001000103000300000302060000000000000202010002020005000100010200010904010c01000c0000000100050208020400020000000300080c0700000601000102040003040000020000020400000002000203000e01000013090106000300000001000001000b03140b020500000c010105011301000001000b0504060401000303040001000400000006020600020001000000000001070001010002000000000000 2920)) (Nat.shiftLeft (Nat.lor 0x1010300000802000100050104000004000100010000040000000206010201110d030100010706000003010101010501000d010300000200000100020003000002030302000a010201010101000300010000000000010308020200030003050109070303270005000000040000010000061b000701000b0100000001020000050300000000020300070800090506000001000002000500000d00000100020006050008020001000000000b00020002000403000b0000040000000006020203040006010804010002050000020001010111080000000006030000000300070700000000000211000100010100020200020000000000070e00010000060000020102000103070003000004000101060100030000080100010700010003040000030000000101030c0500000601000002140000000001000008030000060200010004000001000000060702010d131b0003130200010b0702000a01000000000004030001090004000b040105020601 (Nat.shiftLeft 0x3010d00040205040409000001000202060000010001000000021d07000403030000010003030113050d01110006010000000101000004000801040526080101020a07000000070901060001030009030706080000000000000000000103000000020103040006070000010003000501020004000000030001000300000000000104010404000507020000000202000b000000010108020604000006000109002b0001010107011100030c0901050000050b0500010600000000000401070a040000030918010200000100001a00010007030200000000010000010300070000000300000100001108000000000005000100020002000200050101080004000300000000020002030010010002000000010001030004080300020b0500010400010100030100010101060202000004000002020407060201010000040008030000020000000001040002000000000000010100000508000b000a090801010000000300080504000a0000090000000 2924)) 5848)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x3050703061105000b130000010103000002000f04000000000100000700020304060301010100050000000315010000000102020103000002010200000400020003090400000509000e001400030000050e030600030e000d000200030602020004000005000318060800050b00010001010004000101000901000f08010000040106000c0800080d090211000600010100000005021c0504020b00020102000700000601000309000002050f0006000101030002000701010301020100000b010008000007010002140600020000000b0604060005000001000600002d0400170107040000000304030201020004130105050203030502000002000000070b0502020205000001000006020100030001020301010000050400000207000003000000030000010004070000041700060101000000010004010a02000b010902000f070301010002000d000016000003010b0000000504040202000303050000000000010101000000000000040 (Nat.shiftLeft 0x404000200030c0f00000000000004050106010c0f000309000800000000000000080100000b0000000112100305000202060308010a04070403060100030700000000020209000201010300000e000004070603000703000805000200370000010a00000503000001010000040105030205000006000a0002000e0002040a010c0007000b0a000600000116020400050003000100020b0002010100100100030001010900000200010008000005000407000500070000010000040007000b06020100000002020700000200000e0102000501000701010005000500000109010002000000000000010404020001020904010002010000000006010000000303080304010005090103000700020002000801000100010001000600000301000802000105020600000000010403000200030d0000050001010002010b00050a010001000c030001000003000600060101060500010000070507000001000000000200090001000b00000c000001070 2920)) (Nat.shiftLeft (Nat.lor 0x200000402060100000d0300010a07000000074e000000030200020301000d02000200030008020200000001010003040301000104000000000004050000010e030007370005000000000b0208030800000501010101050000060000020d00000400000601080003020002020100000017010000000200000001090400000000160200020d0400020401000303030004000100030000020100001802000204000003000002080d02001605270000020104030700000100020307050100030001040000300c01150101000902010209000000020000000100030100000000040701000001050000050001000002000000000307020004050700000301040000060001000100020301000000140200000606020a0001020d020a07000005000000000001060406020000020c0000000000001b000003010001010201000700000202001313000106000000000105001002001100070400020144040002050006020302000000010a0200000907000 (Nat.shiftLeft 0x200010100000002022102030001060107000100000b0109010001000303000202040302060001000008020009050000000300000009000101000004020301000302020400020e0501030000000000000000090301000900040100020200020000000000000100010002050100030001050202040102020002010405010002000004040000010000000405000200000602000d0500130a09000213000d07000202000000060204050202000000010303020000010109000003060004000002010216080526092c000000260002000201020300000000010000000009020002000a000203000d0000120313000002000100000500021705000708030c020601000102000004000400000300000000030004010d10010800000100070d0000000000090108040000000100010500010300040006020007000102000203030000000009000000020b030000020104000e0100030509060506030001020000000000010000000000051f0a010007000200 2924)) 5848)) 11700)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x400070e01030003000003000301070303000e0302030210070c0305080c140300040004020102020403000a17170205000000000601000604000000000600000700030007090205010700031c02000b0a02040400000700000304000002000000000100060200070000060103190001070102034a0400000400000003080001070e0001033d00020200010200000d07060103000000000a0003040000000801000101000800010006060602020200070000020000010400000000050101000c02010702010000040108021d00010900000200000d0002000000020006000304010000020108000a000000000a0000000306020105030900000901040000010900040a06090007000100000101000100000700080101170015000506020301110b0000000102000301000018000200000a0000020305010000080500040c010b000000030004000f0404030400050200010103040108020001050b000101010500000200000415020000000f00 (Nat.shiftLeft 0x103000202070000030703010200000a020b0002010200020600000004010200020000000a000000020400040900080000010104020000051b0e0005010018160100110700040004030018050501000d020400010000010405000602000003020205000009020101050113010400000f00080102030029000001010000010200010000000400090000000100060504010100010003001601000100000001460000000200000002000000010004000401000a0000001010000106170208000d0100000000070000010001010102010601000000050e06010000001303020008000b040408000002000101000603000203010200010106000000002102000005000200030101020001050002010503000300000b030001000000000101050b1102010000000000021402010000000004070b021700000303020000040100010e0001000001080002000600000008060201030100070000020300000800050002010000010002090004000300000001 2920)) (Nat.shiftLeft (Nat.lor 0x5010000010b000001080101020001070302000302040009120000000500051801000002000006010117000302070100010f0207000001010501000123010001090c000e00010a00010a000100000002000001080002000e070100010009000b09000005000306000801040a000630000601010000020101000201000c010000030108010000000400050200030024000303070007000200002d00030501090201000100050200000a010a000000000d0112000004090501030b0100010002000400040001070b030604031600020403050e03000002060c0102001610020a01000009030b040400000002000301000120020300010003010b000108030300040007023808000f0900040001000a0405010201030009000900000808020105040100010100030900000000000416070302060203000c020500060000000404030e000001000001020101060008010502000003000100090403000000010008080000000001000000010400000100 (Nat.shiftLeft 0x10004010401000e00030001001e1b0501000002000005020009060200000300000305050b000403010000030100000b00010204020705010103000e052a000008020a00020b01090702040000010f0105020100030804010002070018010301080200050008000000000000060000000008010200000d000b010013000b05000401000a04170001030000000000080002500001000000000006000000000f00070000050d0004020001000008000a000000000000020000010500010105000100010a00000005080004000008071600000000000e000602160007000000010e0a0018000708000505010023000d020504110000030202000004000001010402010001060003000404000009130002030c0000020001050003000000070301100205000304050a000b00041009000001040105000003010d000110000503000100020000020e00000100050f0409050004000c00020100010701000607010003020704020e0006000103000005120 2924)) 5848)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x1000102010214060000000400020200081000000005000b0301010307000200000003100302000603000000050b00040a03060101020000040508070100000700000400000001000600020110000402010103070303010800000104000006000e011c0005000f010000040602000102031200050100020303000000000103070600000000000507020000000000000009000411020901000200000400000507160d01050b05010f00031704000000000001000101010807030221010012031004000202040000030211020402000d0a0b0000030300030005020004080201080000000101160101000200000000041c010200160e010b00000000060300000509000000000000000000000102030102000308040000070000000500000002000606060b02010103060004010203010d0070090e0400000100010805010200070005010002020013030b040b001700040603000d0007020000010301020400020100030a000000060001060302 (Nat.shiftLeft 0x300030106000301130104040108050007000d020501080004010603000006010c0908040000000401000d04040002000102020404030f0000000100000a000002030202000000020003000406010005010400050700021b00070000030001000002000d0102100101100104020a00040f020001110004000c000000010e00010a0a06000b020206020400020200000200000515040001250208000b00000e050b00020005010006000a0104000305000000020a030100040000000900010a020100000204020200090007011e030e0001000619000407000002000000010400050600000000000800030c00000007060d000205000000020402020a05060101000d0201080101000000060600090003030b0400050000000000000026000f06001200480002030000000004080102020000020e1504032400050400000e042602000b0005180000010500010207040200000009000200000008130000000d140000010a01050001010101000d020 2924)) (Nat.shiftLeft (Nat.lor 0x424000100010100080e020100120002020200090d1106030106020202000410050111031000040b000200030d0001000006000b0003020000000901030700010c0a030700000000100207000000000000000802010001000108010000063a01030202140e01020500040b01010001020406010601000000040703030000030000002404120801001203000000010002011700060003000e08090100080200000106020200020108010100000006010000030003010009020017050d0b01001e0503042100000e0300070003170503020014070000030000000300020200000b0005000311000500010b00000300000010000000020f11040b010b00090017030100020000070201000000000006000c000008000108031f0250002304000308010d01000200070000010e00010201020201000004050200001802000600070f0c020800000402020a0100000500000b020400001700000101000000000006000e01000001030100001002000 (Nat.shiftLeft 0x503010104001001010021002f00020301000000010301030900010714000d0401020301020905070005000301000500000003000000000100000311030705021100000404000001000208000000090a03261201000c0204000000030210010e04010500000800010000010115000000080606000201000007000400000000000703000000000000010201000100000800210100010001130000000b0000000b020000010002000404020202010015000002020c021e0007030002010003000212004100270007000305200b09090504010001000b03011500060507080c020505000d0a130002070203030a01000600020100090006000000050f1403010405010401010000010001002b040c1d0511030a0807050100000c020109050400000012060c0508010603000600210000090501020203092205020316000000071512020708000a00090c1a00000a0400050005000600150601050504000d060000000e0c010000000000000900020403 2924)) 5852)) 11704)) 23408)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x1000f060d0900070101010511180000000401020a01000a00080306090505010100020c0000000000000000010000030717000002050102041200000c1c000d0100000d00000002010d12000000030201000b05030204000600000300040011000203120d0000060005000a040000000200120404090100000f0900000110020800040001020003061203021704000007050003021f00140a0700262b01010300020106000e0101070002010012062d020a0000010100000c0c060401000300020f02000005010006090a0301000002060309030918110000070613030b000800010f000302040002040200100000010200000a0a030200030600000a02004b011707000001030300000503060100020000000002000100000200060014000a010200000a0100030b0000040103010a000d050002040400071a0e020b09000008010b0102000000020401090500030000010001001a000e3600000000000b000709050006030001000100000 (Nat.shiftLeft 0x1060000000604000a0000000100030002020001000000000207040406000004002a00030603080502010001010309020401041b0600010202070006000000261100080306100202320600020100090002000001001000020000010100040100000215000706080000000101000028000a000100000402121603051000010f02030b01021e0200000000030a0906000201140000010000160100030023000106030000090024030203010005003b0009000907010005000000040200020004000800010002030000000006001400040012000203000002010000110a2204020008030114021201170b0000000000020202050302020c0c0300060003190b0006000401012500001d0106030006000003061b0000010203000000010200000015000000020500030000040f0603011105032b000100000700000200000100020000000600000000000009010208010104010503020101070c12020600000003080600060100010004030104000100 2916)) (Nat.shiftLeft (Nat.lor 0xa00000b0100070616060602082008000d020302010b0000020000020003020f2e0200080000051d0000000f3a0002080104000101080100090007000900000001000401000f04140f0000050a0005130707005a0203030302000300010000000302001200000d00000203000005000204060c03030c000d0d020300030103000606030201040308031600320003002717090508010501030002000300040305030000070600060803010001010a00050540000601000005020618071c030608010000000505000004000010010401000401000000040400300e000101001400061d044c000c0401020b080600010100010d000100010000010506000203000206000101010300070000000008030b0700000000000102010002000402002e01030b00010100010000001003000a010000040704010202010000060004000016070f1b000000080009010d0b05000001120204082200000114060000000700080800000103021100060001031a03 (Nat.shiftLeft 0x500000b000001090f0000001d020f0707000215070c0007090100020002000c0a08010b00070e0005000a020000000001070207010004020015010400010000010c0200020001000300020c00020200080601030800020f02000000190106090100011e000101020607001701001e030000010b0000030401110505000100000000000000000200000000000005000c07000b000100040502010005160100840813310003000000000006111602010000051007002a060b0502020003000002070900000706000400000704000a001e000200260304070c000202000b01010001000c0200000001030101000000000004020602010006091000060005180004010b03000001040100040b0d040000000000120000000501021d0503050100000200000b0c0205000100011506010f000003000000000018000a01030a060005170000110900090102031e0201000300011902141108040e060504000f01000202010400050000000200050202070 2924)) 5844)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x202000001050c0006020d0800080100000000000101010a00031a030102010003090c0e00080a1f030d0005050b060c03002200001d00000002010203060600000005000015070000080000000e06050201040a0000000200014e030b010003000200010111020006003400000000030701000901020103090202000300010002140002010b0016067806030100000201050000000000010005050301030b0a00220a0502050205071001010301100901020401010618000005000000030600000100020000000001000001010007000304010002020b060701030401040102000000000500000a0005020200000806000000090001011c1700000c05030000030a00000501000100070c010104000008060000030021000001271700000100070b01131b06020506030a02020900100e0015010002020300000001010013080116000100040001000500020000020007010f0c0112000100030a1b000601090301000119080e000006090300 (Nat.shiftLeft 0xb0000000a0901111600070d03060303000d0a130003230000000f030300000206070100030d00000d0b04000616000102050000060002161c00020a0b1901030006040400060103000404000008030200010e0a02000001060000000001010700030000010200010f0000110600070003340200001111031900060101000101011208010007010001020700001a120604000002021b290503010000190600090000120206051c0d020008170006260001050400000100000f050005010208420a020000010d000c00000405010000171701020704030b03000402000200010d0200000800030005010a001b0400080102002407190807061460000201030105001922000801020a010e000004000d2000010904060002120100000003020001020901001d100600060302010400010a22001d18040e00020811060000030b02000901020502020004001410050d0200000200010210030c040004061a0100010003000006010e0b000d000a00020 2924)) (Nat.shiftLeft (Nat.lor 0xb00050104072d00000000000202010200090802020306000101070009020b050001011c0000000e050001060903030000010001010602020400000008040000280c00010512010002000004000002010103040e00040d31070024000a00070f000112021f1b00030300000403020c00044f0c290501020000040012000604060d04080801040000190b0605000004001f00070003030f0d0b000b00000400070000001500000a0d00020216000000001b050004040400000801000817020d0407000303020101000200090000000605100500040f010000060e000115010300000400021d0c0104350000030b0001000700040c02000026030002000002000000020156000f0a02020502010112000202030200000a0a1a04150003010d0100000006000503000700010321000d0301000004000a1e0f030003000207000000010a030c0500150d000305141f00030e12000200010408010500010001050213020002000100000000020012060 (Nat.shiftLeft 0x10f000000080000050005010a18021e0b0e000312010000010d0100000207050322000c450d0618040001010607020b02010200010000020300180106001b04040201000001030c03062d000b0101000a05000204010614000901020109000b4c0f1102010400010d09010301000900000008040004081c060500020006032301081603001700080000040004000b0300010e03060400010400010100000013140403000b01020004000806054604001a040200020c030024190000011302000501000005001800050001050002000000030813110000000a01011b04000c000215040e32000100020100080e0106040000000a0e041c01020014010c00050400012f32052c031b010500031d0000020e09000001010306140300090230000110002b08170b0000020405000b00000203000d0330040700030201050009000c05000000041a01040103020b000a00010005190004010000020006010500040000000c0104000a330f010418011500 2924)) 5852)) 11700)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x61000120b1112000407060f0002020000011b000001110406011b0108000c010000020000011c00090300070406000d0008130302020037010005000d02080105053e061407080a0118151d260403160501000c0a05060000000e00081e03000201000405000201020002001200070304071a0008060002101b0007034e00050302100603000000000f0103520608030801010300000a08010000000304061303030a00000e000304000209030107120d02000002000f000000000200000a3000001d0402020507000007083b00080100010a0005050a01010104020e0606000212000910020200000a000026030f000500190200120a1208010a06030305001b00060700010a0c0600030000020200001600070303010003031008000000016302030700092f0001070300000d080003000606040e0012030300080409110105020b000703111d0a000027030203000a060901010903000002030800050000090211000006000104070108060 (Nat.shiftLeft 0x60d68050600002f0400060c05050001000e0000010607160603020d00000207000000011f0000790c310605010001010103040603070023050015000206051e00000601000604020003030028043001020a0c010c0c10020d011f02000000030333042700020001000007090014061700180d120705000b00010703041d060005061e03020c0a000003030002050b030b000306031000100511000401040000020002050000010204000c070b090002020001000202040015030214000917080b000c000039180b02021200000803000502000702000104060111080833330e070037001501030a13000003160e0c0c05040400071007010600090001131d190f1502001700210c160c00010a00010222001c030000000000020300002705004007090603020500020c00063706000001000102010d100000040506000f0a0004040404004208010000011a021a00020206020000040512010200081500070028000300010000000000010209000 2920)) (Nat.shiftLeft (Nat.lor 0x1000170a020406010d0a53020604001a00030003010a00110200070c0c1700110c1f010703011f00000003060800000c06010300350000000a06000300090407141c04000600001a0000091b00000a0400040200020206040b0704000d00020b0b000019041112210202000000000703030b274a091401010d2407340500040f02020a002a07020a011205000403020515000201080602180101000007000902001d0000080205031000120007000006000004010900000805270504000042000201100202010002060602000000000001000b0023000300070b000211000700010009000705000400110d01000403000001210000000d030106000100040f0c00001c05040007004a0b00160f0200040d000100160000560007030112130c030100020003005e05002e1300050a0000000f000b0201040600140102040001030e1b001f220001080c0d1f09000025000000260a1c01010011080b06000004330b0e040911030510012200000 (Nat.shiftLeft 0xa00150529000403000001140901000503001f0006000700000b2e04010000010006001300111000000300082007000001020300030700010a0c26040003021611110002031000261b03100202320b030105090000150002120301040d05071b0500010d71000001050017000200000f00020a00040303010001000200030a030103130302140614010100080001020905070001001c2005110b0f020206010111010011000d0800070200020000000d0201100a050000010000030200021e11000002000234006100000413080c0021000000170c0000010100020403031700060000003e110c0714010000083b022b040d0702260101000008010c8e0f00030a008c03000001000604060403040b000a0400080a040b010705030100000b0021040501000e0c0e00000000001e01011801010800000700001f09050700041e0025031e1b00010202182914020d010c64000301000f00070800052b260400080a0f0c030c010008000003080c06 2924)) 5848)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xb01010405010602040100001900080c00120802040b000b030200010009000e00001800000400000602070e0f01000003010501000a0100051a080008050e02010107000526040005040306080701000000200009000700010608090103060021010e03030307060d0f030d080d01090c593405000b01020601010501330c0035080102000a0b00004a20090108000003000000010032050b06070022000a020103000403020018001401050000000200003404070004060500001d040306010004000e000c420008000100001c0d0104080213010400000804070207030101030100041400080001000500010a0400001600070000038803000b090008050100184705030604020202310b040804000000082b00052b0209001a0101070002020a00000a050200000400122e020012000004000407000600012f010f00000001016b0412074b000100000012070f1102020100020c0f190400080b00000802031012000100020000061200030 (Nat.shiftLeft 0x1a3000105030a01002801000604010e15061b1b1603000316060d19311b05000a1e00610106060100077800031308110300001255171d0a000001020709190a08022c040200230d1900120000000f15000109000a070e4b2e000103000a0402001d05030000040201021d060c000a0001031915002802010c615e06160001000803090a000d0608000d0207020315000001050f000200150300001c0003000e1200040008141f071a00131c230f0118060d0201001a08000e04000e000301050046000d1100162b01010708000004000000020a0001000400010200020501020216070a00070000351755022209020004070400000a2400300b08200524120200000b000000006a02050503001d281702001101061c0002020002000013000000000503000e00021477040700000c47160c0005030000090200080000062f020f1400093d000c000c0f04280d10001c0001011702060f00000109060f0b0055070209000008000018001c010b020 2920)) (Nat.shiftLeft (Nat.lor 0x61100061c0a0317000c000003000002020222320200052300040601390103140400080000000201021118050506080000020000030208080e0811020d1206040c01140101010a0113070f090000000500025a000f00000200000400000001000005030210070609006005100201000d02040a090e0a172100090001010f00021000001a02030214000606040802000100041d00050001110b01070605010704000e08010e00000e0c01000008090900003e02000a000000000026003b000003130000000b0b040003030000200001000200005200030b0e0b06190001000102000401020520130709020608130000030a010001570b0802000102000d0111010c00000026000b4302150000040f0c24000b050b0100120b030a00021f6f000400000000000104030000000001020000000604000507040902480b000000000d1503140408200000010d0000004c050c00000f01070000030802000009030c010a0e02000800000203260c1506 (Nat.shiftLeft 0x60a020b080f0303011600000001010200000b0b0002005e00120101023117090501070203020000170c0101014a02090a00010403020f0201090300000008040204040801060205032d0c052600050108000b02060522000409351500160c0b000e0f00200117030638030b000202010005020000040a11000000000f01100d031c00050007031205070304010314061d010a040000002500000005000901020702001e0003030c13010b040e01000504000303010915001400070704250100041005040812030001021400000000003600000202001b2a010504010000060103000108000a00000003030146002312580b00000904000015000005040f140a0a030308000215010c1105010307070b023a12170e011301050a0006050000000000001d0103000203072100290030260900005829060602070c0a050d01010003000002000301520401180801000303000703001401023009000502020001014d01020000000209180200003a0756 2928)) 5852)) 11704)) 23408)) 46820)) : ℕ).shiftRight (i.mul 8)).mod 256
def slotL (i : ℕ) : ℕ :=
  (((Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x315d9e0000a96cda6c387d18bb44e0000000000084a200000000cd04fa825294c5a5090de75bb904fc95ca79257ed7af034002224e0e7dd2b2100000000000000008b80001d0298b6000039a00003d8e000000000000000000000000000000000000000003bcb5f711982a63800000000000fe3b30682e2805802638ea0000ccc07e004631ba364945f156542880731d4005a1428e32e680eb071c16ce28c8190bde9a65e081cff1caa8804a0f59ada48de4d155a68f4a815c42b639c6b9bdb458a8462aea8fcc968dd0000204200000000000000000000001370811d2b3900005d2192fbf72204ecd65f73895304ac80beb5a8000000000000003e240586ce26828399d1ec15cf400000005d7753940001a2100000001e213a2d276a4c89f9026e43e467af8de153148e5a9d8caadc8d0000083840000cf5760147d0a18d0465db55d7922ea2e431f05bd053e29985cb2339288ba995648e55280003b3e044edbd6484800037000000000000090353dbeb17d5a15980aa4e4114a982bcf6c9489d3c7c1e9ee34e384493119bcdf9613128600000cbf19cf5384 (Nat.shiftLeft 0x2d2ceba000086a8400a13318300002a5a00002be9264ac86c5f3000000010538000ab8eb42ec8099ae51e71196c67bed126546f4d2a9abf6ad98dc0c1a9566f8c3600013f7800053808744c7f471b4d1f2005bdf80007bfc000092680000000e3d0000000068a5457c00026630001629800010c1967200000000b8a5dbd665a22e00000000ae9a0392cd14346000000004709f2400000001ea549948cb80b81df000001a059fb3ad4000151bdd6ea28b722e1a3825990bfa18a0a49d6cd65830954700000464b588d586ec4d0dc458a6213ed4110f8384f4301861c47018b30a82b1225ab427c83b4738541b5302916c0002149171a15989fb2ef94460dddad030000590693f9bc609791b9c0aad04d9bd600000002d4853681280bb100001426933ace59ceca02a07881c242a80000372cebc400007749d180002b35bf2c48b81c600000c14a0a48c4cb7c0000226499d239059e76e88b2cc2b64cd358765515667acfe52c83b05d23d41532da5e3c484547c0b0a6642cd58000000029d80002ceb000124b66839eef000067e0f615a2a00003b446e532b7759a9 3280)) (Nat.shiftLeft (Nat.lor 0xfc980001c9b6b44f2ed8905c0e178a05c11ac00007faa6f2189400004169b630000af760796cf91d392dc47df65ef88ef38eb5d3228400000000000092b466f6c14774c9cd51f029fb3514a8c800046640000000000072b25d44000283b27e610602fcb0d10000e8527568000000000001fc169b04faad2a99453c20c1e211a15a8000898a133dc778ccbb60488e94cba1420a32a780000065052d67c0de64ce9ba6a07ae557b30779a3a7bb027453728ea4c6d561190a40411226130443c870e095da239087f648086b0d50921f09ef4305632d9d2860488eeba5027a7b650f2a213304514194b14d77502d43ae6b7df649104a2274cb168abbfe15760292a06373363e2df89db7289b7b2474c6cea31ad2576d8b62bd8c8c9e802bd07fe21ff24a2479990b839b2a2ce36285854a176814265d9a86e5ab141a762f33641343ab1ca1b414396242c1bd1a58e948dda4791f2c25e930ae2076a020000000049e5bb04cc26b2c212481ad86b34ca44700004a58a07efe668dd2c99498754ce6c24ac723a16a10f7b40005b8a9bd1c702db6920f3cc63f9c15951840 (Nat.shiftLeft 0xd47be0000a8f6270251a8c8000027e700bf02acfa99997ab5d5c6800e1dbbd5cda25671ad9faa6c393e893d02ee8bca000098acc09b2a69de40001b23800025c2ac118c52329000053c800036c5000000000000f293d2f436dbadd86c89aa99b149343e342a6c854da900003be56a888b602cc000069980a555b003df31d0000000000000000410bf884f9c296ebb9a76470b800017078000000000000000000000032b0a0546c784d705693268261800d07b4ea0d62d0000000000023a40000dc5c00000000001439e00f141c00000000b39ab589df8000000040f90000000000050680df40000000000005fa28a8fd7d51b17ea557885a501500001d246118da49bd76878000366f8f220000f1506cd9fd6000096343080686f084fb9b46e08607715bbd8935740f4630a46800063e400000002c5174c55c8e5d7800000012a4800025fa97d2efa8aaab76433160f4000049ea92ca480e209b4364db0399299b1548176e6b8694dc18c4eb7672d67c3f014268a25d7f1000000000001d6158ed000027940001f61288a7860ffab46687eebae4be754904562e321 3288)) 6580)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x1f00007970000000008e285d9bf1c6fc74a3077ac2f24f960a48d66855db5c089a0e4150bc2d53b46cc29388c77aaa72ef797163cfa2970f29901739ae75e701589e625cc6d66f9993b51fbc01f35cf9288180727ac185693a0e8c056a0a08739501b31dc79c127086711e4e31ecd9b56650000358a2a8ac3d7eb505ec54482ea36021e1521f2da85dd45410c5a243930f939d057500001fc445d58470000b5d31450000000026ea0001e6a0000765a91e40004ca64a570ee083ed0366bf60001fd3000023095c205c78fa844b959e2b14a6f58757698a3ab51016512027013fd978b3208df9872cd9e3ac71fe909040f07c4ccebec9640f78ac456e00004d0b8cbf4ec06c05251b1d4ece5b5d27184ca27378ef3c1cd2808b7ce532b051a3474a30f8fce80aa0c9b6aa8a000000001c10696c746a188000157c4c757dd285350d78388699600000000000000000000003d9f881e00013f13801528a567191d1b4a382955ad7d93b898cdce04975b949686cf35697f643d30aa80fb8fa4138b031c0bedc2aabef8a3b4a501c5b7ac598c0002c5c4fa28c1a0000a8 (Nat.shiftLeft 0x25431dba2f225e07ece571ec81a7860000000000000000000aa01e75b7cc2cbc81cc0004a540000a83e82fb07619ba0e7c0002ee9041a15ac00035068616000000003a68290000297f2163000050d03aa4b6600000000e1e57a780ce945cf7aa353382ebd1284f4c346d56f7551da98e6360ed8cc61c1c300a1ced35914351e8cf0bf29d370000952ed15de7508730000000000000008e4a0002072271d5166c9f122fb9643ebd499cc9914503e3a94d02259b2f09c4d4c8425c88d51def7b04a4227c184251a573a595b0f8b2b143e0d10e29e8749c000458c36fec7000000496000000021e5bc123a9e000000008946e3d554cc878000964b44c53320852abf22a3469b2ab5a610e28997f000000010580000094665944f7dd68a7be5b8d3ae041b04f097e53978000463592720002a121f495bf0000044ed7e10000000130f49160000393abad85f800000000717d4fd00006e4d8239507afd2bb415dfd60f57080000ba900009698631c740a3b85a32cdadf708e50b4645fb5ac194ba0e5858e94ffb4d3812f4b3800017b200000000000000003e273d886d48 3288)) (Nat.shiftLeft (Nat.lor 0x400024d080009fb8ed4400000000dee320474d50b519c0280d85b2edc47ba62fdd43864b241a0d10ce0c51fa7a68c5cacb0000064e9154000337eaf26cc780003648a3580002c08ab8b51931f2cc574e3d00d46540e19543200009038cc68000a6f20002ad49a874c5966a94c92ca35d2e49e08ab27266f36dab656a15f32166ffa233e44f0010859a44cd24475508e48208381fc71bb47598ef866c3e255dfcec4c14296b435552e082d40a213abdfe188e81708ffc04635a835190d97945093c6aafcbf215454684155066cc742ac24b0344f0cae310327efcd2781a08f5371550b8dd48242276e6e6ec7e18e8f9b60027468d46ba6c6ed7e8bbfa474546ea5228ca0ea7a30719c42670701529a2919d9187bd5ad24bca6d51cd508bb30326de1f7470934b0c28218a372fefaa2175aa3c29b26ae91be48283a675589d4f90d8103d190cd50201b6e9732fddc9b8b37832187ed26d53f71f75c5df9b184129ea22b916bb7a531b87a780001fa51bea967e0208b150f2ec73c00000003b58976100731cc966e88a186a29469fdc0002cde8000abef31040000c8f (Nat.shiftLeft 0x4e580002722a36800000000f1b3e686c16d12b0577c592618a1f0000000160567c157880000f9c64e04e2a0a4c8a583ee866405bb0bd5242aca958ce392d4e2c71a6ee523d0ef8b3fd5f604980c802e0831c887c800005c547f95ff45c9baed2fa2310e44900000000a614a093553000021e581234a70000a04ea710ead26650cc659c560800000df86a280008c3400000004f330000fcfdf511f4f244b1755994c56850f843c20f60ff69f8ed38554c0c6a3e881cd2bc190442fe722ea4a1821f40029af0fe6c78e8f26379caac55b413512754000468d000003d800000000000e704000000000013bbeb55935f00000002be68000598e000000040ffa7880002b42a3c400000000ea483f90001308d88e1e162c1152a58135a740000dbbda1199fd650e3480aee11d69934ca4000049258c240000000000000003cfceb600000f30c6754ed1c881e74d70cef088a22640aab8b610b890000afed920b31f7948ac6a30c800076fea2b2c5ed2504f2528484f5ac118c4501f4986512000000001ea1c55958ccfd84a81ab5c14bd4ef435223ec00010ea40000000002 3288)) 6580)) 13160)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x2af343055c9000014ac2a5b3b928555007c9c80000000000000000fa32fc00000263000012a0000000000000000000000000001a5a57ab8222d52c074000557b16889b3acdf148e8474dbb80000000000112fe066000019d00000085045f27e2000000008b325e630b968280001e8a98bc7dfabd4094b239c0002d5a509e000000003a36e12217ed534c15477514b05d494f716a2ef5de5ba1f14ee438e0082c9b87a1e00027c0b33e8ee55ff0a9ed661a7835e2ab2994d30000000000034971f8460e9902a8080000754800000003164e4682444bf81abac2758bac9559b42d9e90ba9a544a3b53595118b954bd51f5621e93015b2e000000020d7123006600001ddd5b5a0001670cfa625a41786510d457071e8e0a710000006f80001258800000000000f9caf120a18a8384a180007cb60002b57d0cda1d00002ab208e90000000252f800000000214000000048941215e1f301c2514f2c8ff2587c8b949bb86bbcc3952a6dcd021a3da7a43e926cd1b3cd61b3cf6010e43fe296f47a0534400003e1601967528000113e0000000520800000000000000000 (Nat.shiftLeft 0x605bf00002cd72b666502dde64520000f6700002c2b035000049260000209589f133d419137d84e740683ba2375eb21a8231ed8010883794cc602ed0ec232d0a932224250893d0da8ec6b1069110e1992350b700000e6ca72ededa24007138d352318a2a8000356ec5e207930a588fca3b953c4d21acdc30b4ca2812b7970a04979b2c39745121bcc60516b1cc0da809758b691db2478590946b2742eee10b0a32ac393310cd75542cf6be53a3c522800067ca00000000818650688b2165b7c4ad0e3e255c9838318ee25495fa1b4b32c254bdf32bdf8754f210429c1f8b46bc2a44000086892910be4d86bef5af30d062bc29b7d89995272d6e0e282c760002cce0f060000c288000000000010dc9ec2800000002b4c8fe0000576e0000dd580007700c87ed45b5724b04a4140000000000000000004a5d000005b00001f4500007ff99a50000976639adb9bd3030000424aacd0000508c0000000259e256736758d99afb00011c70000000098aafd581e0bf1588f400029833cf214660002c415172ade9321512a86aea1ac7d8c2f050438bfe000247b000000000 3288)) (Nat.shiftLeft (Nat.lor 0x2aa85bf0000000000010610000a8c4db0c19a304881b2b65ba89a67a9d84c6880003aecd62a6a615c12a4e8985cdb53b455f421e2d23482500008c144c0800000001eba8f51b0aaaeb475631488ff019a3a748410a2801b018587531750a746649000048617244b44800000003ada000000030610000fcee6e6ae820000b0585f3b5d2a67e850d85e8000b2a8000067b9d5e31491de40000000b0da618a52b89a90000d6d4000000000000000000202cb04600009ed8000103923f56fd0000296edc590a09c59a8c0de6800000004f9602cc507106014a536fc930a6d43fe464400000612950cd5e80003ba900004ea101d00003d2cf05893e80000a3567663f880000000495400017859ce473dd6b0a0f9b2d090ee18d829c95bea81847207e27e5e9ca4000388d2161266800000000000daeec581bbb957400016ea58d27ac0a7d9fa808169b3e344104a9a6e34b4c55d2b2a852aca29a8e809543ea74cae89a1cc027a72234b8695b2ba1c852221d110fdf11096a200002d791930d756260b8440000729056389106318f23cba3800029836120f473e6b50f63c (Nat.shiftLeft 0xc2c2614ae527e0d7048d6468985e0071f0f48610d3a5bb4d762d9a1c52ade3e0b7f780000404800000013cd0000067d0000b500a10c0514c7959de929cc6091aa8fa2d83a9ad1f5a612255f1a5c88b45f521a55701830e00014bf2e553f8a0400ed14d538da60000000000061c8cdd20b081ab68968081ef58c684c8a0000000000000000002a11a2d568d400000001872929d3ecccc41b1700000000765d2040cda1a4c52e8000a28152bdd5711d88ac61b26bf284b97746aab000048f01fcee0f2776d41c495ecf657e7c22e69b68709d368c78849e00000003a50669f345aa0b9e4d000000000001654386d207000022578e52028105b000093c20001f2e2f070000a00437cb161000000000003a1072610ea29cf575598d8e8097a517a20000111000048b9000000000005a6f701f26e55914dd2000065b9f590c2784fe716a48a34b2000067461538000000000000000000518b69640000000a1f0c9fe2ed459115baec9998186194d3af1685df83cf721e00025a4000059de5ea000031ce73a82935bedd7b01b0e6215eb240bb000000006db46ccafb518ce 3292)) 6584)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x7e10b258d32154ba3782858806579570ca2fd0f39cb6327bca5765ae115439da0664000054f7e46db5c983c0d028ed4710a9d504a541655917a880004c420001fea0000067c0000ad395862dde45b969151064140d4f650aae6d28b03de00003fec9d26c69cebb9f8f192f5608c6235422e8236a4517494689d0d1da88639d5a2f2b4b00003e3616440000c4c800000003478576862ab28d6bc6322addc6eb251a09f7914b000140740000e0d9d765a5800000008c309c116ec2e9d000000002ef896e54ef4d54df29896317cbf827a0d0e500011c99fcf1a84106915f0000553c07182dbdb7022e6000000002be80000000560c897a2370000100400004420074000019d83890000f8f800027a68eb00000000000000007fa0000305c000000007139cf27e24ab825ccd20a9f2a822ddc90c5323d60001983800069f893c400026ec928e0000000183b37144ae11561bd16c7a2ac800038291ae800021c300009568fab40000df9095f273293513482b0a49d692119a7355aabb408a306ca81165783f4139221b8632db49b55f94c866f924e85b53f0a88aebd (Nat.shiftLeft 0x30660001ca61ef249501189836bddb023a1d894bb110c9c9e382c48a5b4d077f45824cd98f670814a98364000040a6cd7c000000029b65fac887198f73ec97c67e51c1695909f127afac7badec9eea584090794901160eb117bd6b60327e13500550000c261b9f8000a7405b4e695a15162b4cc3420b205f3b6e68add8901bfade68ce6a7731163c84f3e08534fed10db20800000000a4c27ac9803d1c80000e17c0000000a13e000086d8000000000009aa41adb5be4711fff2ecd04155695a0255ad621a00008af0000000096ce248aba876966c400004cee0000b9400002389150e000098ad9fb0000dbc9c059b81085c57626a89543927f68be34080351236e89c4af073989ba6a4558a3e13577c07f46de4fea731c82c99402aa90000a3ac0001b97000072cdebf800011712d580004becb18e587c43ad7c37852f428bb1a41d3f0cf145fffa30e66d8b079f109cb971182495a3d8000b2992f489622a52038544447122fcc002ca422ca5800093854a420200a39000084aa90382e70d30c64aca3d808771cc965d88a1cb82caec7e4dab4a3af48a8b5ce180 3288)) (Nat.shiftLeft (Nat.lor 0xf17584da3c09d10378bc4c0c8c7ae9d8d091cf6cbd1907751e6e3c7c1477d6104fc16f90568658abcc239a87685a12918227aac6890b2dc1921c895028a12667bcbff64308862822b35c1a70478352a392ac1d70cb3ac4fd9e07b6eefe587ab996b568cf14d498d3377a6043400000002c2c1df87b680000000c01549adb0036d478ec2dd02e32f69278a2620c26a0f05b41b9500005b4c030800000000000afd4db157bc0bcd6be8686c16600000b1667441c909a5048d34cce97abd89bfcfeb1968b20cde840deb7b44a7f4a9c20282a0856e02a5be32327572e7e923b48f7d36f25f107f927281ff75545eecb20f6a8887d4beb806f4f801ab4fd14f7a60f48e228f8a2dd09704cdecd98000afd67085614d2b2713c0001c0e34fba13932b5bbf3c777caa00022a9b6ac02400000ada39cb00000dc8b1c0000000000018cc0e023ea132a176c88edb1307b88b22bc9c7feb0a56766a3df99cefbf956a47fe02b04c9e3fac5138839619c03acc35a600db545e4124c0858d21565cdab08ac0ef885d644ea2adf3189f4601ea49cec06dc6f2f742b9c0000000000 (Nat.shiftLeft 0x952340003a6a349f4ea000042814624ba0000058744f45682483380006530d26c9be970a13ee00003d380000000000000000005a6608cc0001c8787bcf598dab0000a114cd793bf0926547e1e458692531b06325cd64f097776d61b6c323bd029f5218b45cbbd172e52c1c0c38a595a9493d16947b501889c7bba74e425805f415498d5514b74a643f2978800017e51c897b1b58c18400000b9f35a3000094cced8bfcb5c456a040004d740450000000000003caabc60815478d96eb0804e3299550d966408e2420cc77e40000efe3100084d15b9bcbd8e32ac4a410ed3519f0b343f19ddc127e1060a3b400043f800013e281498822947ca6c2cfbd7a870875cb96d5d730579264c5d26ccc9a24343d803635401a1ec5bc0004ea28b0510fa15dcf4d01f508464693174a74950e06bcc89f50fa5ec670035b2307ee012163ca781ca47ba22939e661ddd40b10b018819df021ed46858353dc91f766124425922094f1d6b06fe1894197e76442430930f73a503aedd8558f7d266f0c798f46a3d2beb350e485a9c54ffc970e524864292d93bf864908bf4dccb7844 3292)) 6584)) 13168)) 26332)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0xe641c06b17bcd0e21ce409c82af24b9cec2d2cd1fe8d7b4ffdae66ae2a0002310d87362d444d9d341ccc08df33bd163cd9022312ea41bd9eb0afef47312e69b77833041fe6319697857d44bdad0c9df1d154d5d38bccdc121f6c698a0a3a846da9211d2ba487816f20f25dd4d2d4de36bb237fbded82fe78701ce22c9513250fe63fba3f4f853340f37d1c642d436c164055671e4769f20561bce544069c0d68382b16e140edcf710d44d40ce6978d9da021102ae65ebd7ef5ae6ff542b82e4fafb8345c3a0596a07da821a11f9b9483b82be421d52fd2a8c00015de04f18c3d6841d499ea4af38d072739c62533251db4ac790502c12229d65bb5e8522c89da48d9dae3a301316549d3d707debcfd3ab17e6028557aa72ccd80326871a030303850000816dbc9cda769c12ac43910ee4b5f965019842db965520eb9033842d776c5cb6ccabd143a40feb8be6b97a2d025d3ab1286542529395c0001246b0b80001d6528cb8cd91a2c835c613000127f40001acca20e943045e25075dc6104de870000ace00b1e0a60f254cc25dd5b5526d10000000000034d8a0d (Nat.shiftLeft 0xa00bee41955ec9e4ed1b557d2b9f1becb7477baeb5de4552fd039f4d8851f1cf612baf1661f302c7795894c5d021acc3ad76c94d5193f7c32b80001e449b260001024c5908a599cc068881abba4978800bd696418fb3c4a338c00000000000000000000008d22a539dea0000288f0cc00000ba2497abdd82f680ea072a0e45ea056e36eaa042ca6bd4d409f4084c6688284601e6b2c7c1074f0cb0e02240446083a16f19cf76a147315b66d435b9a12235aa54125f2e413e28eb14a25301a6e508c340001d95916efca400000008a752244d26b5f522cc0000895a77d4088000096ec1180000a12a2678000000117e82cfc7233bab18516710000886c00020ca86697b4c0000db380000000889e0068bda13001efc00040c000004744000000000000b08ada800014b81a9a3b800002da20001588d98e645aadd53c28081231cff4eb364c58a3604d980003eb114560002bc4800021de00000000000584a04c25070000b13a27a800054940000000000045b00001464c000032537c2e1da0e10000b3b8baa0047a5624162000028fb97c630f4788a27000000005b 3288)) (Nat.shiftLeft (Nat.lor 0xc8d77fe276e3eb36e8459f0928bf82bae5f14c8e18bb28c34ae281897b22480b4409aea0cb9a3e67153052406c73588816990d0a4a76aeda1f0997bab78986e2ed0e6459adb3da3c8070280000000000000020e83cb5528800012b9b5faf1190e6bf14000000021b1800014705b7d32723bf8e6912cd462290e2af72e8e3bf109935ec88f224e000026fc3ca0000076500000000000000007d639f000000e3000089cc000301100000000429875232f4bcc69dba6cd65aa4dbe976d35207c362d6d7148ee213e00000000000938aa510e831ea8b51e4afa68551d28289128c7d63531894926b516f8000ad2302b64b83db49b860002300000049af4511c4a3d5a9e86b980f5c1df300014c309d3800000ec3832583c50d23123760b29b68400000000000081444ee00020e9b66190a943c5804298aa85800022f0d4c4b45b4f76b6182857ec86d715284ddd3a00b5bc30f4f62589c328e560b0c894746e111dc91f28a0eb7f4b79d72107b68eb2a4ac23c17a0329d65420270ea22198e87addd5f266fd213cd2f80ba60001d640000a53040e0de1c6418014bcd15 (Nat.shiftLeft 0x1c36b6b368ecdbbfb2bb218b23da41e2892068a27cf50bd88028f4e92000001e7901509a912f97c740002c3c16c098befa0208843fa329a83b1bf7418b7a93161e8260d630156330cb63af056156391128880dc40772f0a9dcc0c650f41a2044e06c6885a9f60d35ccf36e2762c682a14ae7650000004d0000b310f8500000000438a00023608ac91cbb697ac1a4ae200010d4e25a000000000000000004600000001075b86c00002905c9d000000004e104163ba5b1e308f800000008f90000000001f8000038b8f82000000008c10f0ca1255402c2784eb4638153cbea1522c2da4aa2ce62b3d4e29091d0292c810fe89fe21b0675f3ea002e81204efb4b199d8aaa9919132f6a200b4185472bc38e7eea5c9cc8d673b751a504cbb82d9312da08f99901498cad1b1927800062d66bc1ad388e7918a8bd896a21bc1f472b0aafe80001176f2c07bb2d20405afb92d96d6f89c8cd04400000001764631446dc1e8000101e6a8b80000000b99184ca11362fc8aa9bd33912a18ec9c171d4a9c1e2910d4b3b329faa334ecc2288f2d95231b25150404990d8401d8259 3288)) 6576)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x53f037c0a5559f400006c700000000000047356e1c99e259a0aa681054e76c088f21d77929e2ab3642055980004e709158a4c0000a688975056c391100005946073000044ceadedc70da6915c000013b4248d00005574000179d237111b400000000000667800008dd000000009ca0d90597e5dcaaf3d4719168339512fc2aa8ec30514ad0aee699ab3d2a77056951e5738612bad9f0954f0fa6810d3d55652da480000b23b4dc9dfed8a305600011e1a62a53e29a1330ee3ea1b069392274e74a34ca8206ba7c80e8a7aaca07c698983ab3087355f0db846f0169f516c174a1e09d2a7a6620eb7f35df48b040ea3789b24ca28ce9b253099ae99700002c543cd237b619a8922a726298c0ec00004cbc00000003f4c3aaa00018a2afe943d87914000266fb3631addda5299d21a6bfd902c877a4d5f0fb4eab29df23dcee5a838873172bcb3d6a45382e0658c7212bd83bda7fa3014e4c00000000000000044fc83951b5c00025040a3837a000004bf0000ebb96dc2c6b7b3071bc3ba8000af1e00025568ceda5ae7dd4f4500008310921a30f8000000148343558 (Nat.shiftLeft 0xa520001dda8e2a41c000005a4b47f59c8c3b2259014dabe0aca13fa1cdd65dc39308b6d9fcb066496a393c539a3da98d88da0e5622f0fe5800000004bbaa186d9b434c0d9e84f5cc9b2ab502b553a3a4bcaf0000f33ed4dac56a3ee000039f81b23007263eba790267c02c0cc72880002c16000000041350000083c0000000afba40de51f91ea40ab24aea73384c7e388f393812f1f32d525f06a1b5c432c53db07b7c0206fbd2598a6f1eff08868c55062bf488be5385c4c99ebb9e494f0c76840e940496c9d92f00000000a2be448466a7b38db84d57a50b51c4000000000000000881800045e260ca1e64000000000000001e1c4d1a5ea4000000048cb65631414509000000014fbeae100003a84ea9000012720001678400000000000943c000000000000002986a8b8000000000000000b2703de5c7a9ceab442fbbc000237a13100000ca5a1e17ee0dac9a623907996a94eaa6d9efab15c00000000000000000000004c44946441308a0afcb000150d10924bae00003a100000e2300000001e4f000085ba00019249e6b8f5eedeaae93fe1b3306168000000 3292)) (Nat.shiftLeft (Nat.lor 0x18a264259354fce0cc66ff8148771b5654072003b0000000000000009e52000272c000000000000000204b47d20001f1c800078b87a00000575423b69f282f211998ebb2b5c466a8cd4fa0e04ce602bd56864ea8e2e9bfc698f42e654b600bab2721e0d375b5d96cd55ca19c71f6f7032baa5524180b1bbe91f1e29b86f716c48442f600a12ec4b241a180e664d8f3900ca65538938923ad84692ed2e473254f8cb6627ee70172d4354f126e29ab4eb2c8af147eec2a8508ecc23f2c928b3e8ee50d5e60e5c53055f5ca6299de2ad58f94f8fe32976406e3c916b0948347d2a43709e02522f259c99194214ea4b73abaa98c3594396586ef2800f003d19e1ca2c147b9eb329290c8eb7aa15d163f00fcf15aa390f58f8ed9690b77aa1424b56a94e52adc8218a017d959600643422c0b397844d33d21ab573323ec2d4de78aab229d5049241381d540665475ab2a6c24d508c6cb188cb7a7ce67c2a1a80006eb07a989461d02aa033fdc18f2e313c17696ded8d7203b6b317175c1d0d34350a5cf9f885808d52305d13510d27e563269c50000463552b800020058 (Nat.shiftLeft 0xdea24e90f427a04b0ed79802e2596666ebe4bed670065211494c4db5850405d7033f2500004c3c572c9a77270333c8ff4fe472d0cdbd91600004f260469bfc302500009dc400041fa000141a4000550c2a9e000000000de00011d5c094bd1daffea96624987600c876759232470a18761a8cc743943a8448e76d984af75dd0923059319fa483d249c448d27124526384a9257c199b4085902b4d4e5d4a303abe0466d5f184a91348c1f661284661061add9a10c18951d03802a2dccb720bf1ac0069a74693d18d987608d67635c320e81a46d0000059cc00010316177000032403a41aa94e670eccbbcce83a1808fc600021a2987f0413639c000000059590de400033b2048200012b9410b8d24ceede79c70b09967f21dbaca069fc4932eaa7a7570ed35a5cf3449358ea272d8e96a9a76ea4e0784ec0f1e37888d5048944007ba65b2d16d898694234fb10409bcda8d328b8cd48000655f24d2b1dc34b802c9e566d1baaa13c687250f2d21c2dc62c1dfc31ce679ab10a0c58ad7203fd6b59a74473031db2e7a7861128053201de38fa60c2990b5b05a5d9dd884 3292)) 6584)) 13164)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x76d311ab7e5cc923845b761af0dad0671bd502e4d5d0dc3ad8daa432891cbe8000913491f6186286859ae1b60000000000006ba028137460b420000000417000000000000000000002ea80002321702c000191ebd9119069eec2d707a6298eafb47f1c57e8656ecf48ce843b00010a6d53d000051000000000596f9758b1c0000017b0000847e526be1d000151b4d64c4e18e72972566d80005cd200000002d623da474eab693d6800000000c14b726000015c40003c1a0000a4ac0005a6d503630f4000544b80f4e06a4d10e972796764ed2b16505b30ce1da8a41947a300002a1e170175680000000449aa58ca50615197492dc0b971714ccf8184943fe7db84c839753fd976b4ae94edb21c1b7c233e484241f294aa6e7a5d6f9c8f650a3631150065141000074744a41cee359c56f290d97f6a11e85a8fecd57500342c828f2900f9a686c0316f647f0000109531a0c750000000082bdd52d27a005f07c99e1bb79027b037c037558758216c1a6ab016e150ae08cee23a865bc2a620988d105a6acc14d0a5db051ec24e76cc7bce8ae5496053d94e452fc94 (Nat.shiftLeft 0x33a33491221693306cc5e5f24c9d07a90f68e693b4c1899288d2afa6896d5813b27ea9e592119ab6834ab762fab2e39919365c35d39ecb1c4754eadc1aa344209106482062037813726b9b2b5a94e925d2a2e030923c051ac472d6b320f2b134c414d6f664ad03a1ad26356a7695058d4da8e698a0002a7c181c465400000000b0b87790c76bcb800000005ca07520000210f3e743110cdb0c433328b2c20f600011594000241b0000e552d4a12f42d443211a3f31316916561e26d3926955d64c61ca383167b0da75b3ed0f9000000000004991755a188c0003f9a81fcfa640652cf654244b7cf7809c42ee80002ab880001d922e608331ddc0b815642d29a1cf33ba00004ce87cca3235618ce49f5b016f06d58d28000aae849c1c122cb467b81f6902c000096c4000163e8493486a69eea23db580000cb31f1056b764aeed251c897a79e5e000121e0000101f3ee2ace00000000aec1b5180008c08000186680008c92000000000b9b09200004de39ac42ca4b787f621a63ab50358a1d2b952de037916aa000091f6f761933bece86fa93b1b31bb0c911600b53 3284)) (Nat.shiftLeft (Nat.lor 0x39bb8e34d1b1cb8a1b01de3d8ebad570235a221f2d11c0ed06c234f422c9f45c4a68c741d35ec40d8fa351546247191fa584357fcad5cf2c62bafe28ca8d54b1054dd680000408492c00005748000183a000182f8000b68c000175e41c100000000000186f8876db7a999043d1530588ca413e0367366e35bc9524f699a00000000000000000003724510b5cc3ebd3b74e4370a5131de719f405231146dcb8314da0dd60b67ecb2cf2e294d35dfed44f76766fa9123a5ae732017e9fd917ec860e6fb105d1dcf9d3339c6577cc12aefa548cbc188aa000081dddae08e0a906789cebc4e2596f2577cfdb57354bb695b800052b6005200011268136318600005c342086c2163a4b6b07e40000cc6abd4b5c08ef6cd205ea00007d5200024c03e68a3771996c3c9ca19eb881d5436284521890b3a552c483186cd6c5cb039875f2e85780e7bcf5599cbe8ad3cc0fca1c66758f04b87a1602458933edac09c6c821c8ef19941fd2c4e6d39201eb3aec041d6f8a31625351b2ae1908d00000000000066001785dbd6520b38308681bc00000007bceec80000 (Nat.shiftLeft 0x4d668ae51ed800000003bc2a0111128b00977c68b428e7abb0c2a2f62e54118e5740d870000238d134824321930000d4100004b4b00000002c209f20000094d4000000000007700b31979ca0ce3994000195a000032e0268acdc701258d80001a726c3f4e041b0ca6164970f95e8213dc00007545f8537297ce00408a12000000015ab4c2221965d82f931f18418113610d459b1b53360c6b39ca84245423fede387984d8fb652703ebb8d8c49ea86eb61590d8c22996359db31e1783e03f80e158000000090fea8704413b8d5f823029d6e9ceacb51053372c87de93e8a9e368302ece5cc369c2b14a5c43a55088c415162cdd51d82d348b6ca2d6ccbbc2d8d8afce887d8000801f23bd3b60962484e647c229c98d9e3905594c9d4807df149b8000000000002134000156e0000b675da9193600002bcc00000002cf1672400000007dc40000000000055fe7b5ea4b927f0000c3751d98dbf3b280000000213915f0526e10bad9440c934e5a8c298e00000002841800077e10ae89a600009e4400005418eabab2876445e250ec1d5f12c1f798fc979cc2e04ece800 3288)) 6576)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xa515b3a36e48c27782c8d925ac9ff141711f0de5c1cf063f0ed95609c86246ac2fe48f1fe05fbc961e4192ab081c21bd20fc356364babf711989e913f213c6401301612fdcec0e20558ec5693429e0c4a7d7743d081687325b56fe293fd2d5258400000598c2dba747d7e00013cfd851109cd8319fc50ef20f7212d8064b6bad925c9a43eaef40000000000000008674e4254fbad60051c8bd206b800000006e917ac982bb3f258f68944065b3d908e5af481ee8bb0eba01fa80002a046a24887b5b70dd0000244ebc4868eb3dc80e4d8161a7a6d11afa43875262ec05d4500002e251df400000681db4e56c00000002953624cacf24cd10aa3b70d18000054c529fdf61173b3e7cfc3400002ef8724a09229280000000eb68cfe1cf92006183a60f0d47a4022f5908129140000d30a815ba4f118b65ed2d20c162204130ac998bceb4ee919693e546b8bd018d94501bb914c2a44447111fb1f1ef4891d128179216ff3e7e9505eb00800013b1147285160550000587000000000c0600004436b606c65a93f000000000004d1779693ad40005550335e000000000 (Nat.shiftLeft 0x36b9f40003b6f06413ab800000003c6635258790000083b44a662381a99bfc12ea3fb578696629aa65040000479a96657bdb1685a631b644e485410000833400054760144be08000075f000000014ad80000000ddf4000216d00006da000000000d702c1849646fa0000e869f85a99609ec0002cb6914d0000000000058a112cc09698b6ae7a265e3954098b4b494d8d41d20d595c2c3d0a2515743640fd6f47173c24b9a1854169b5f1c33969c9cd8b530aa219fe541a73219d7aa5484ed4d6485c6af00e860083e192414f5ba6e5459d7cfc0691238cf98271430d572b4e8a5eb4f4ccf1300006a32d344db58000b09c00000004d642b661e380000000b340000000032a21eee51794c820bf502006427e4b749b594f17ded5c49b581c2bc8fa54c7b84886aecc359f3668808bc496423ea5b85442236ecb9d8ba4e6fca2425e675584898ae692d89910dfb51d6a94a2a371734ccbda6044462aa81c3a52570769f6ed509f9aac42ca399ca86fc7a0e05793a39f24b460e1662a359a35e22c78191332c88d5e49c6418a529716002551f2b62b051b1118be9ade49 3288)) (Nat.shiftLeft (Nat.lor 0xeb8489e51e9498ce6440001ce031ea9f9a7e6000095340000230b28a000000002bbb25252acbd829fa800033bf52cd20400000001536a3d01620521309d64072e3c3b7a0001fa3000025af13240004bf711ae6fba11ac10c7ad6f40469d408043a80d0a662bcab65ea647a73d49e7b3434d8d6a641be000000004b78b725a48fec4000000000000000000019c8e2b169eba0171991eb04adfbec46c224aea880004f4483c16db400000004442000000000008b204ff4e9a0f3b890ed774c4dc7e25acd6b841a3a5bc032d25e93cc103e6be000022f8599d68c6000159931f410dc7d89339c5a6a3eca0f645e46fd46484d72942a3bc0eb2916400007feb1580001bb709c00000880cd9d2b300000000168f000084d88f267faaf683e8c341e3e8529aa28b52c8447a70500014d66181afdd0000f534422192f18580000000000000000000dbdcd06000148d8000047f60e357154eca5553332cdf1cd2d354a4693c4ea4dd37081cebd35784db160d34e9f526117c33cb64c2553680c80bca000038c800000008210db2af926d5f1ac000990a3a5320000fcca7691f (Nat.shiftLeft 0xa47cb0000000073d1adf80000000b382551aa1442e684662cd80008f32593a422a4127b4a9d688254e015d8600004d38000a7f2abd5b758bb32f24e76c3a1b1b235de39b449720542ba96bedc9b9a4e46b724aa5952a825e584be09a802ce6cacbffa9f823c2460451450563bd99d72b90e7a8254d553e63325f71f372eac0000ab0564a9e98000217a000000000000000000074180000000391d00000001c4fc13381460000000168f4202f780e250cb500016ba1b879dff846e0ac5f9c9efc15a8000090d441595bc00028ebb1844e8400000b0407e58de779a27a41437d4e0000000000000008e6a4870000000070684d300006cbec2b898158ffabf12050000000016f4000000000000000f8f00001487021c000000045e000008b64d9e18918b2a0ee148d3d7eb018c658ca9b9af6ace70791ef1c499aab10a632b00009f6acbe017a3da114275ec53901d991db6646ac34b4fa80daaf5cacec0e0608c23cc368d9c8ae1f60495a0b64f1f069c96d64b845249c88e501bc9b61dd303553ce8f40030d0e6c0000000896c76c8000000092fc20ad5780000995e 3292)) 6584)) 13168)) 26332)) 52668)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x820000000000003eb1abe0001112c8bd12236258cdcc0000000895ebe3e62d413a00000002d51ae42000000003b93b9e9d64043e21fa4a622ff4f50ff788769cd0fd953973ddc22e76b5089759109a3c948a22e82c9967b101dcc94d6a9b6a7df925d4512abe4a2caaddb05dacff0cfaab08796a71a682068e3952451e01fe7ac1ad88912c490ecba62a6004e13c0003c0f067aa16d4a5a6fd016cc58ac8b40ec1436a43201d8c9b039a437e67e80ed26c1151104c0cbd01d01bb8000000002b6055d6b8c70cb6b739b4000000000000002cd233ef000033bc7804c25aae40001ef9376539e2e9a49cf4ad81627132a64c29fd78f66ca56bd00000cad3cd40004d5034dafe510a84dc17b60bf5575880000000042642109f6000129800000000994e8b8e2f1c70f151898cc00024154f5af52842b4caa00009cadcf3527e006e22b24e3d66082375978fca2e8d9710000000052e115b68b9572388230744000000000008104c254c1398cd2d5a7f7c000000021d0bc0409fb6290405675656accff549f198800003456a10b26a645308658b02566d018000397acb (Nat.shiftLeft 0x4f0492413c1837537ba7cf325ace8eb1112e10000281acfb2a80001c65820fa7955492b9c7d3d2d2082fa90314b03bb0502b0890396ed7f04c912c1c9aeb2efd45508c7cd1187124ebe8b9cf65192ac42556cbe8d2748c6e27f0a07484832fd0af4baf6904c5445c7f93534a30b6827118b540000b5f59a2800000016375069b44e0000cab45218000715600024a9800067ba00013240000a00d65541ba0000175f4f96d77a6b4000042c5cb7c09d3846ae8000000004e3eff604b6288d105f13223a190e68e80b3a824026c457d053fe0ee9bba187e70412d63a19554f6d563d292430f18cb2d5fe861123652c0c000348a28793b4066e56aa00000002725b10c73041f115f98a56a7e68c726053f2863692b69b5b37fa67261728000522f6aed6a65cf3800054a2aeb0000446f21e4245c2a29618a1fa4bfc00020365214000000011178bad087800000005f520001ad454489bb939343252d4d3d0ac2e99b7032b0f4a3fe5859b4743fb674feca8a3997494c7a55893b6d2cb60001ca35a6609e50ef5d1cce1a7b740002902a82743f0d4d912b2ac3000167cd6 3288)) (Nat.shiftLeft (Nat.lor 0x451778000177bd7f3999a34d5f3fd2825373274db6e85cd46cd0288cd08e394fcad3f66c52f6a1820aa41706bd23204a8f1a0efc0ba8ecae2fc5084fcfb17e0de696cca2256cc13000000c7c134a00017ecbd7699d219ec973308117632b6c8f145d7000130384534d240f040b6e2e0094f28ee0000000000089f60000b7bc3e17530cb6e4ee227d73f50a4d6bb48ce0000e7bc0004d3ca626a1b48d81f3db596cd448ec908a98ec0002361c67d33fd0aa0d6c89d2440800000000000000000028c0000000006af1643800085ce1708bbba1f3070c89c4b88be9d09692d3c5bab82f7a853e69a542dd0b61f4b1ea2d20f5558a4840a35337b00016af00001a52000000026bbd4d056a72a8585c53aa5c2200020475a4e578f51f8abe80003e9cebd4b1638c7000006c046e11bb000000000003967630098899100d6b4bf2123181bd00229c64389cf9285514f11a080003b7d0000000000000000000e65caca876c7fa46d20000219a4b973ffc395d24a27549e39f728056ace8dbfcf27800089a6a4415d392c5158ad7f800058ef3dfc4414de52f808a3c7c45b0c (Nat.shiftLeft 0xab7230ca08a9be7000147f1b1d3eba78ccfde6065b3fb1dda9f1800000009ee6ef1400050f59304000026e800047ea000000004ab000000024cfad1a0e976bfe2b60afe67c12205928b5d6289f2f041193705557b411c90e00117c13284ded5424c80eae1e55bbb4000a66fa5a914b2de99ca2a9520bb761aaa918c04a8afb63f0e00003002c170000aa54ab199d20000000012e3fda8a2cfd1c56b2a65357073ec30200007a1a91e2ad700000000b00400024073cf085bc02fcc0b696c36a872f0e831aea00000001e7d000000011b394101672e890342833091062d3693db493357e0fd8f29467a2f12e744000506b5ba4ac2e5cbb5c210c96ab14accb4621cb196e22aa25b05805884bd18000a6903c49bc6aaa8784848ed8fe2ed1a724207c83f1ba0032f2be1f8d000054a8000165e422da012f188a8934ab911e0090b1f0de641670749acbbf3e46cb1d040003c8508a4750c00007e647db68f08145b2c833f601da0dafe38eb6e75eb830000ad9a000114d115a8958752c092ac6d6966fcf166907c07642d8b808fa8308a41340c5d6b3f917a61ac052040 3292)) 6580)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xb2d4416b0e4a93493985f863dfa81bc9f56499b4bc18331998f6eba1d8a455b116ab065b1f643d26528a2a4137ea47ab490e3e56052de177a8000a3b4d21e9df357d0ff130b67c1d10f0852bb85a9635de94400001e41d08e67ab13b29be144100000000397a0a82226b5c0caeac3c397892ec7f590cd2b7a0000000000091760001d54a934000000020b446512f35363970e50381f6025f6bad22640001351c0000d19751e72bc0000f0c5e7af8489d5c9baa27a4efe84d80005b881922138a48e2b3343316a8b8b56878b1d95cca927971a000000000002c6a0002d4280000f921e8a53c8e82000000000000d500f356d6513780000f68cc000000000000000016b3c442ac82f3080000000692000000002d265ecf456a4a23810633f4acdecb128295ccbefcb13447710d31bddaded446a54b59a23feac55526079100000ed50000bc29e4800009bc6f1c015400000000000000000000000b9b160528580fa03220de3cdd1b45c0000b212ed500000000a100000046b0f8800000000000000119a24d824436b3c31f14660b5e000179701e453d0a688be4411a (Nat.shiftLeft 0x59964f02bbd8ca60000000568d7638c85969aa0809a0aa872d02851200001b9a74131d0367d4144c3da8323e966ee2505da5d1b2c5430a2696ba937eca3d0c3a92c7cf488364ed2ad19b98000057d885b6fab19d8efcb65800000001d390e471d00000000000004df276da14e128d63272e951c5a58bab912b8ed3f00000000a03878380000000833c8348000a1090f1c00000005f135185f2a5158125446a547e4e8d927a00023f627272992569805f2b1d12124880344b39d93ca08c532c89203be80eca61650b9b29233065ddd6906c328301ca3a75c738d40d0a0795c9036a6b1c67f3b2e935900c9154309b5395673968ea83635f0fc3800051901d66d90a8d91eb767675d2cccfa03ea6e85df1e5758af7815211abea271a98bc2e140000c09063a5805e175b340e774a8c4052128526ee74122826692db6163685300006f280001ade129d68a25ee000050afac18ebfc00000000000000000034cc52b94da4000010393a4ad1508e59644aa03b61d3190226848ad5805dce0b78c68011ca4ca9d07f8e8b1e54455d18b0c59149ccdb13630d0229d78359ad4 3288)) (Nat.shiftLeft (Nat.lor 0xdd8a9cecb60bcddcddb4d0df4c855a893fed0d923cf5a314423085775c9cf8cab39fc236e35697175b156e3068e1c4147c513395e8492831a3b23d11a61acdae02b3e356c32f0967255aa061dbf26240ca23a49ec7ce22398b3320ce5c6475ca252ed83fa1648c0d2b92d0c2637653449bca93270ba64800000000000000068e402eb01e1af92ca6a3937980000763c00000003ac88570845ba8d8e2f4cc0301520b033d1131a46920100000000007a50e000016a5e67447642e10a36641a98221734069438370e89bd4356c3a89cc7b672a3465fbf952f2631680000000340532f8c1798340000c6700002b080000000000050a5459d0b4664dc4d16e3ee5b9597548cadf448669e0352834c255fc4ff34416888384e287536e943566a2c2c481e303a8702004cee548574cd2ca0b5139bf16dc00001627a18c289ea6c1dfb00000000000000063e606a84bfcf8b6ca0b0ac63f2dc7ae342b8851eb03c818e0002c5d1826a36f2394ae41d3589de68fc6ab456127ca3df83098b9153b158d86df18739bde73ce0ed946c00000001bd72d7800000000cfca0ae0000 (Nat.shiftLeft 0x823885e831e0000c52d8a400001e26c5dce268590e442c3040314b20eb24b82832d00012a7c3f8c5ad88bc58fd80fb63213751266250218f6fac000000054149e8d432672d4778a7bc93261c1ca621803220036229b864d055dabc0103650e91490fd48bae98d558e02320353189c6b95c2bd29e39372bfc201499385e01ad56e9cdc5883e7d9d6a3bf710f64ae45cca368f55ac67123774fb6a92216554bc8d44aa98000c63215b2869a823a508296d964e5f4854dd70962b6116995421944dd4d4e4293c82a72008d2a6c13fee66b502a88e1864d6349350054e0b66098f586292a37c80c92cada1bd210006f0f0d1c99cbedabd1502cf73cb91335162da60699919fdf276e01213cd40fd12a91b112ea1dad20745432607b4f4bc5c79111168ae609c9dec355b31ac2ab8c1a9a4966a65174189c12d474a77640891182aaf403815cb530e82105478da70af73e1c9a797350a513218734405eb7f9b69cb3258460000267cedd8eed00007e3d54223499c741ff53c5dcc61f9e1c4400010f354df2e343a1800018250000550253ad7aa06df0ce21aa00000e16c7 3292)) 6584)) 13164)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0xad3c720a6c0d2dcaa9b66470a11d530d2a16dd6b18a06d9c50a0c08d11a789940bf91d55249491252169ddc4e0968b0000000000000001e1a830a26c44372d8accfd53e2a9d06c810940004ed345d536240001bd806b6ca10d462716b1016be617b59bb4a773e5030c0c4c0bc6c4190ab26204f2c18acd804eac50f074292f414197446922cc583d1198af17bd240bdea095aec59a71d61c8bcf139d6d3b71a4f000c5e26329434ade6e8ad1c271399f9006d0a04f2569585285bd4ab6294d2e8dd06e02233d982b45d14ab44a4d098943e9292f55d1441165a96a752fe8a015b921100e2f0da8d93c7b213627ce141784ae48d8e5dc50fb0af75b0a822105bd5c4bf612419f60e5c79d362f000041830000000216c866146c8936c00000000001569a6f4c89e0001631688d2629783ce1f0f1029b48f720001c9cca174e12000007321cea80c0000e649a5b4f50d669fa9bcef65fa4ee4e4941d007c859be71ab6d6133eb7d83f7801758f314025d8338f7f5e2afd8c083707ad2c48c78b000041ac01c197c8000000034f9d4d0283000009be671000079bcabec (Nat.shiftLeft 0x365bce0000842aeff000000000000000000081b80000000295b069a93b00001ef834000002fb70a7c08150a5490f8f551c0e23701d3595cc7c0537192e0f42dde4000128f7df5649e5abbd6a00e60002893a42a000062692d88000833629b4be5d02336b22305864aba3b0c2fbac00046375a74c38c2ffd0a011f8d0b693fbe7400013ca000000008bd4000000028d882121366a940000000168d2784bcdb1f7668d18c7434fa1e142b88e15087afe91b60d9dc129194455de82683c23d093bd18a72677079c00028f72ee57e2c7879b9e0e0ea6c0a2d80000000261753face6c2c9662400026218000b6e20000dc2931300009c3800052593dbe0000ba189df00000000c8a9dbf7d08000000000007a50348ea694c804f6675712b19eb4acb43236bb4029f82b8e1b8000555fa4f274415e8000227da92c28391ca9800a063d3f901405c1c81214f58e1db582ce21c354d652ce2fc643842e8f40f95bfd3a9000075ce87d1e801485b531110caa3cebc49b33250f1c10766c3a00000da000000000001aa80000850414559bea4453c50825009baa8f0420e66e808 3288)) (Nat.shiftLeft (Nat.lor 0x33f60001d2236e6b19c00017df1b952ba65bec0000000000000009c79fab00012149580993c925f3b68fb00e8b9ba009f8a3a8000a6084e3800015e10000000000000005512173000057f59dbe00000000ec00000000000051140000d3fcf57042aa17ef22a05f1d68b146302812294fbae4ab1000579520b6a1087c461d79296006baaa9a18b91c6cc3f8482d8450dbd3d2d2ee0415440e5bb8fdca04f1e9652fdb3a355e0ccd04edb9ec72c849a8e0e341a66aaabd052eb8ea0e7595e1a8214f34f3177cb862303985935e2b4293a642e149dd5eac00000000c4f69fc22459853cc40002595bfdd0000ae1c25b3e0f6772a93a55b8000a64245a05ef8000189100f50e5000000000ad8000096856c3022dd4ec01f12aa1641423bf8b213a4b1de6e360289b8703a6acd80fb274c5a61ffae57a6161fb4ed54cdb49aa87b60d080cc6702de9272a26670000cc8400000004e7e0001eb61cd7000000027df15c364c49e6e08700000000e74c000000063a8000101ea27927772ca0000126b9502b0e800029743fe0f54e29a10a56ed80001952a46000003be11cbd1 (Nat.shiftLeft 0xd686165c99c45060e2142b51ac155bb6da2915f4ba087a56d887b880004726000073fac9cb2f8000224a26966eea39d40002a07779f53cd0ed375015160002668a2bc72d35c517b9a3be00010012520800080232c740000000962f64b4b143c396234f711d5aae622dfc4b3e0eb57ad0000c47c0002d25a7794f420b4800082d50c8657500000000000000011f3630712a5100800089080000000389a67393d81c40bf7793f800012674ceb385a61d488cdb41a7be30a00002a1349a6ee2eced8a3c6e9e969997a4abb481f425800000000000000000021a47f8e76f85ad00000000d0a5c9a0c371edc7e71cda8000000042728521709415a29c207580005398f7d578c927419984038844bbc8010d4eca9553ec62d474d8877f80007550d518000354e045c0000000000021500001c762291af3600012e70000000140ea9af80001332fd6014ac80f89e296f93ef8fbe18bac48aab72cf21dee000000000000000f4ec0001e3e0c10484800000007ed486dc819b9500d33593181945179a824c495c2b3b4137cc3f43a3134010e31e607083cc42cee2bb975b1fee 3292)) 6580)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x619cf43800000015a5a8b4c31e0000882649419dc0000f6180002c120000000000000000000000000000001984cec513db0168944691e75357c40f404c01f5eb0bc2bf14eb02ddb4d54fe6ebe00002bde000131ce8ed89873e60dab8e51000031ce95840002fda6012000000024b4377c89e23082e75081a6caa0fe259d953309c9bbc3a3472f2c31d0648ed3652e43646cfbc3f0b6e11c84aea59239466d5076bac452c9948fac680d0e0f152eac1403cdd35d200002a394b43df62d1aa429f5d92020eb22dd53f11624000000022e876d5613120055df254aeaae89326fa02fe3b88d98800007040198b8796449df20002b07000031b286d4f601b4233c2c9b00000000282e000000000006eba67946e902257f3f01325ea000054d0000099e25833d521604000000000007ba88a954d7370c58d2c990c7d00012a1479f5aa912825159225b0a1000000002fe8d4c8da0ffe400000007110ed0df37a22500016931c0044478e54865c87d0000000117dd371b04945645e04a6d00009cdcafb800000008ba00000a4c800017fc000019b2e9e75d2e22c9b6036090 (Nat.shiftLeft 0xde2a4b3d7b6231ab51225b082460c1e654002d24e8156c58b88255000073fa5c639987a60a135f41c9ee81b077929f6dad8a6a71e1cc27cb0674c8c78658aaf8b328f578c0002d0100000000000470d29f851706f4ad5c54deeaf4ef70000239ec45d31cb2196a94000179c3f816522ef0c33a9bfa4026bead2db3dfb17c103b47d0cb3b521a16c8b57cd15000083f00000000708e000000000003b8e000189a800000003432babb81f65d0b50a731052f8d0c0000dbe48c07d5c0002aa08000000043224d980000000000000011648090000000000009dfe1d09e00d9c750294d300000eca1366d7de297d7a50000bf0d57f1c7866dab6780003e412e30fb21cd1824d93ba0001f6fc47316e648b40004b83000029ec00028b72068983595380e798553b0a28551c722e55ae979953159c4ef204000273453de5eac5c7014b9e6e000016abdb89e9e7635a7a1b55000000004fa2f55a5032d823f5c8da47011b0a7e80206390069f0eeb310b00000000000157c0e4cd0843872497750b45a0acd08671f4a836c8d0357e0f6f0e612eb3bf6104d5b54d1625033412 3292)) (Nat.shiftLeft (Nat.lor 0xa3abe638590992543c49598dd3cf22ada50573996941d9b367c144b2f300002e3e131b46168f1965c5827446cd0e44045c960ef841d925b546b379c0001101215ecc64c6f87b08e0a597c7ebcd71871f00868ea54650fa6c4a1d50162a270e2c0ecc68000000046ba2ef20904f1152580d78ddd9beed98201e03cc962020e4b3d80000000a2a50f4326575c6ada29a32d4500012c680000000682b64466a7b1fe022735a0000507588e322f54a90df685a7548974322f80e8e642ce05d2aca71303945674be2643a32b57d199060000000022500002001227232c0b1e19886560114aec200005791031b4f74c740002c82c4a131ef31dddb134030a88bf00b48344263ae6fc6abeaa215ee46191b9d00005d3600004d1b7c1ac240e9626cd79a1d743d6642016a0ae4cb450d6745f422923aa19848e08ae0629acac88d025ac6aac5db084f8684ea720bf8a01164cc8a15a2a912319231aaa34534bd63d019ccf801d2fa6ecaeda32e47d76d94783e7fcc745147728e4a7818f25655283c043b94b4afacf2cbd62e16a98afbf42b2b85a473f65ba3e686f69944a0 (Nat.shiftLeft 0x298ed48a626de15fd53e85612dac4a8a94dc0eda2f465a117c57d3e0b94daba4f880c96c80a402a60a1fc7f75d2915756a4ce2e9e468a888bfcbd0d444d2b95af6ca31f0ab08a5af91dd848f0dc72d653b454dd87a98872a5e969fb0ca3ca69fa10f536966f8ab6ce5048074314c57ea6cdadda248f4010a00967a60ea69a9a14095f806a2f6db33ccce7858fa297ba88b7b290951a0d4156d7a7b63d26bfa4f525eb21dc5a1a9b5409ad4fd661528478c148255c08b9ba8a934c442e156999f2559c0939ea09694c50ab600711309876300004e7600000001849b3ca6a2ee6844025a085701679243984833f30bff52bb974f5d94f6a00251af293acb55dff2c2df82ea2d714a0529721530270f7c5a7180065bd6c45325605e226e6a2000000000000178e800063a5380a98da2e0693abed57428f56000000023b44259000107a80004cbb0000f791b4a80006b9a2646a9d800000008a057e696cc000000004144b6e4e18000000019e764c154950fda54ca6d4dff83be90bb026800013e433271d1a84dd854ccc791d28b0e9f500000000fbb000045e55532b8cc 3292)) 6584)) 13164)) 26332)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x3341e3eba35a214f2cb2096e3db952c60c9415c94d4316233967fd2be40526fe8f2b470bac34153b59d4295444aab6f19c04f6515765814c724f632696c72041ea408a4f1168131153eac9d631e4c8c6bd22084341122ed3656814f39357415bb9fe0cbaf988bd79afd256e42d551110e784b427ba919a48a086d0e811ab1a5551bd3db5702ce3ba65ced3cf7480002bc6dfac62dd29c2d67451d7fc13630000000000031589952e53c9ea8f080000f869005c75e1474372cc1ea39413487bcc188ab73939c75ad6c548cd0318ad548d325a109d31a64e91bb15b2bae1ec9e0888c6fb1630896b4f5a9a962cd92ffabb4712cc6acc8d80002f82781179d563a188c000166606dc4f9e7bdeaae31ee92820001512a98c719808b66271dd277456a280001a920000b77c45200001b40eca4000304d0000305e56900000cb2000114f9eba00014af01d23360263415e4000053f85da015e82711ef8ed9524c5bcb5ae9a9a0c5468ed581a64e00004b82865082e23a95439b7483e803249213aec3a5106f42972e719666d0bd26fdb2e135ed258f992eac46bf5111b (Nat.shiftLeft 0xabddbb6cb47000093a60772fe674b716f8000000000007009a9f200d0000703292600002d3200000000000770d01746d1b2030ab33a827ef21b2206034dc0001d38000085c8c4a826576d84a88000526b0434a4cea535a5c7fcf560ccacd8cc0000cf8e3278000a060808c0003bd53e42bca40b2233c000057b581ad7677f1a484e54855d799ea54ed6f111c159da8c0da3093456028901a9d5d546265667422c48f5a9adaca4cdc788ad739210a02cb35c94f613885c54343a1242277000027ec0001438ac1d31cb000000000000bec0000ce40000000033307f8400000008889016800000000000aa487cb83e3497ecc90000000002480002b7e84ffb657456c5f307ca546c08661ce8000a39200120ebba8086b0000000000003fed2e5800000003b340002bf1800066a800367e33624a178e239179170b4ccb29a8f249aed1cce87789e11c57a2a6f8c67be4b122397397d8a1976e75c0846182db31bafcf4be4f5ebe1f6cf21f96b4c033f15244f9a851ba713ea2d53c3df302b533d3e7e6bcb67e718ce8e111e984b609070d6388d5c1af0291ae61e10e 3280)) (Nat.shiftLeft (Nat.lor 0x172a2cc9f8a7e303d434261444a7625724b93609be87876dc6d307039a180d41940c6d45822f886f53f8285e926e89065d50ceb42f00478033c27b493f5785d6801a6809e7d548d209041ba06ebce1ec40c474cbd4defb29c79c5737f539553c898ad4636031800000004990000191301fb1a8604dd3390000000000000002416e3725e71ebc4ebce081795b9485a9636b9987d2d67586000000000000000d9c41ab55241cb6f03620884f500013f75bfe000052ae5866d69552b00008f4000000008f2442f2db1834b7042cb14abc0c807b780002c47b13b00000000000000000015c42103800086df3b38205525e70ba0000b26b9ba00000001bdc901394eeaa04b9596bb1ecc00000003296912e85f1ab4000000002338000000000000000f3180000000a9900003f5b04914770dda07939248ffa60b3a54b00000b0454797f72940504d93580002d005c4c5408025000068c987346d685bc24e1187d2249036b4340003c9fabf6c5ccbc1254a6986f1c4cf1902b63ed0710e8ccf51ae0a38600002dcc85143c85fd24ec4b4633828da6000000000001755800 (Nat.shiftLeft 0x49af66843a1546608f802b0cb446c36fc46af110939b50465152e1c646ca9381130ec775813ce260c8e11603ca072b97c228bc0d2130ad3ac110300001305e8fd9ca4f7137126231de20aac33a8ddbaca1194ae904d3fb4e5a36c73594b94aa950e330023decff8ade494bcf82d6ec09a87d66130850a4874489e7853dca53286efcf6b1305769904f2a5e88af6f040000d6898ec266a237959247f709220002c7f31ea0000000000000006d0e4f8000010200000ac6c00057de00015c4e38837211b5a83cc0560000a9bc5e3aa1829776c5881a4dd1c4681a9d34324eca428a4c09a61268cc169bd8e3ac54f8000572968081f5199d3810ac15f732cf05c407c940001a200000f44ed9f82e279456baecbca9a96fc13ce58af41d1223af131f274ad61cd54089f1a412c8369185692d04fc972af94cd25505c1162f4185b526ab396e0fd04fcd63c90203f3166507aa6de05828ed2941a4b6931166f048d922c2740e20738a5b00039dc40d347a1ee6ea6e058b450880723a1c06877871fade7867313c72bb6a57a26fd34203630dde617206675235f3a95a1e460c 3288)) 6580)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x32042d3fd04c962c507f50000aed5691edaa330508ec7ec80005b1fa3cb038cdad263e07c05f75630800048167964c1184c3000049a00000841b31616e44bb30340438093c7789dc28e91049c2bf40cf848b3789e2d8fa0a7b46100bb8ac474e46129e8e52396b09f48dc00006bb0000000000000008fbf4f98170000091f40000fbb00002bef26b83da9ea271063e2e1600bff3792c9fa2bbc52b86800000bd303e200011ff18e680002964c04d04f35896296542c000000000000d8e30525738e66000065c942c2014f812a2b0000489b2f19f1780005996c69849b800037d2f0bc000597f7fe23add9a6a2f308629d80000000041f41a880000000000000000002d1b000000008d193d32bb45de1f97303db1a60001cbf000087015b6c25521688a4cdce13e69c3bad82173c8243d7961634d61f36871f59268f6454ccdbab588bcc01ff00000e3aa31a9160000868c00023e4cd1915b8673a8d54458a16631588adafb12674841c3fba656a93e61627540c331aa2d79c32d49795d02f71a13f0fda3868acd90c5acc4976880a00000d276f6600000000000b3c (Nat.shiftLeft 0xa70f01e843b67186d0580003b4e0001855228857be1898f8300000000e859f65cfa564e42e80769256b036702e4396b33620bd3b04000000000010e944b880000000f24cac82b430000383eb34aada4a51333c35290ecb0414c780000000b1f503c41a41a823362b9d800025861c5315d9e63d4f77ec73b5e8caa3500000a7a4ed40000a4fa82313f00000000000000002fd100000001335a74f46e400000000f8511f00001a082cbd000000010092d0870d03e7a91d800011f200000002c2e00000001a310021000000000003fbab3128f49dca422b2c396a1ce7e88d369ac13e4747065700009094ce78d71178ebb5e8e8d1a6317400000001c8c87c0837cd4fcd4392b00d785ac80f8b212f81a626516d37e036518f180003dc6256112cb872805463bd2fa8000b01400006b7419c0000344c000174024f72d9c498b49c3a8a87c1d32a67153c26ad05ba31ec40b519cc000284eaa5aa07506cb72fb12a0bb6a02943da7ec3619f8e8000a064ee7120fbdc10000e3396815565a3c9044a39f146e0000e0fce2c0518000163f5e1e20ff00009f589408b5f3b954 3292)) (Nat.shiftLeft (Nat.lor 0xe5a09254860182cdb8f8851a4370046cda73895c38ce5c7258908d85119fa6b2c1784d20e5271232c0aff56f80003dd6235719ed156c623abe64ef5c322158406244d688c3995804436761831fa6797279d40002fd8560d5d04e6c11f41fff20c00001fd790cc0000c69d509198cbe36773918c3c7e2ee4a2dccc30ffa1019a7b0d666c2edfd8e773f693bc076000863cdf7ae736956e0d1be3c520981e45ba92721763d996c8f8d3dcd5731e278c741e1d2c85ce7d24818553400000564544da50e06fd28599d6cc36e8fd1ab9730c5360fa39c7132c0e49c097b21c9c93566450f42fc2dcab460db947779968d6da2f6855307249598ee1d69d3872a01eaf2c85724d321c9e95d6ed7df86274030a35a282b639053421041bc75ee9f3ea3550000ca08000000057b40000b27d04b9f009b81d6920f0150098c5e362325b12f495400000002d18931040126c5609e3d199f95766adf6c6140003f6f76ce00012a1b43d87cc171ad7a097226dceb799f4b349617691612bf9e4e29133442429ba3c5e8c1cf9d67082737164d3ec9ea854a3526d74e1fa37d34a2c13 (Nat.shiftLeft 0xaa059f493494d01a2707b06b15d91f1b98b3eb083c831219c279ed46c4692a1511e29ac4a459021ae24f8d5892804f1b115856b4f85695d39045ad209f2d9cfa8b292ad89969e56ee06a10d72fade2002575f1e892a7e7e365ea8d5c874eb2fa9571ce3b0163bd2b5e268482f8e3e42e186092d0715d5d00c15d210c3fc1a38bc3606dd6b32d1486aa5d967294163575989acda68d9c17805506478c8c5cb1fad1d48fed22ce5cb0be378aa2513b67afac940dbb40fb06c40102a7a9aff25d344eda2fc00802c62774ecb0366137a163074c12d075fb53059e93b60889038d178f2520b2681609b5fd8249cf2dae0299463432df65e9e2a28df028751fe2a747bc27803049dbc23b465869cc199ebd2f083926f8bdf22de06085f5824e4b9f4da69900b8ec3248280bafda713271a0e7118c50cdab3a2fb1c7471950ca8e6f6bd52e7d34f2b849602d9e80004b2c0002bc68995821ac2d60481db9562743b8a9cd9875e80edec7fc4f1b93683b35a5847a253b71bd59779aca1a7316d6596b38606156a7d6ce0b651742ffe0ad04fe341ca614c2f53ef0620a6692b 3292)) 6584)) 13164)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x522598800009e1b2eab53873d484a0b4e81c56fdb95303a49a69001cd673aea67dc62ba8a6539a19fcad74a704f1e6c81af1240a90220088296d92a9f5007640003c1052f8f38adb61c18adbc3718b5605b49f60f3d00003e0d80aad505af8800092d848e4bb4bed779dc00009e8d1a596e8000000000000001462551dbf0f0000bcd4d4b33e8051333b4c64a74e4d4d1114cd18f9f1d8e62e13d5a29475a74de20f24e983eb04f66ba480003f2a0000de600000000b47e142800000004d66bbbcffb30d0ae3dbc08000000000004c5be9e77ac003076700005eb6f7755880c6763b362a6d9da84b2af4600160c55298f994d9475517049a7f6665a89549a6ecca214ffa24665fc3100ad2d2123508400003b5d7df0db24a7db22410a03ee3f219124fab158c6c7d221d12d8a7c4e200000d810816175d58fbca79b531d300f5a67bad3212ec8fab7ef09b67e39ce917205db06a71d26000044c4ce2e0ba1a760a68640dbd1c8161852f9dc0002a1d44cc091c0005a928f9cbe79ca8d36f0000e1587ea2d820e9800008eecd87053b00cd2a01e9a1dec37b81a4 (Nat.shiftLeft 0xe66acd441d0f10b14e9d2da254b264c8e6f915152f9aa15a0e4e11b41c3ad94736c9e7141434155ad0d4ec4be88eb0d0912a003301f92f4209cb9b0892d41057ed84b0753359c5514a5c357c0d1f21c5d76223ca5348b3949521f6317e625692e38d6d5a2400003fa9e7cc0f8000455a55ae3ce6b41000000003e000fda88fa2fc02623a500008fc200020de2419552cea70000496e9e8e000000019b460400002c68d04813ae61414f72eaf8ecedd06a5805872856bf19afc158a1e66108c0cdb68800000de8df980001f9e7458a19570b760c07b0a75cf12503ef9840000000000011f2000b1037c18a7d6456ac3394870ce66ca35eb530c00000000000a2615fb5dd50d1f0000717ab959a2fa1112850000509400000001525c04bb37e2af089e83f02e3e27ead1ecfe9af28e69800009160f9e4636069800000005b90c3681a23c0f3525afc9ca763720ffe83343906e08c76cc0b492c312f0a64cf7000097056c5dedc86149432fd0c0d716b099a4bf480003ed40e7a7f9ed752cbb4e48000206557460000000252108926a2c82fac6a43827bcb459dc422f7 3288)) (Nat.shiftLeft (Nat.lor 0x362dc8c8c2707d1c313ec6042b61574bb81e5b57692137080ad2446e1147d0a0000019070000ca91bda89f15970e5ee5ec0000000064f968b13781d8432d1044033a3003646c00029d034af57f9f3c289d04940000000000027ba7dacc3b979e64f4e678637ad4800013dd1694138c77dec5f5c258000000000000003525155e0002da9da402106000219ba0ef25e018040000cf15156000000018cf6bcd53da139ae2499e2951291a800000016d690db0000a09e0000f1e36b578e600000000bd553ba037c0005b016466713e49f185605bd5ce4280545282a1538de858aa658d140715e5a2d21006dae59d0003e58dc00009d8c3e700000002d6680004620132a92fcd022fff655a8b0b851abc0afdca7b49d11b26fbedc812c95b5e43aee27d59184e64d48185927ae9738025aadd4a5a6a68f7a0afca0086cb4a6668a643e867187269eff9e215a6103d9a3016611412ee685975abf715d0ff695d004149987eb2c0fb9e42aa51579bc52a245d28e215b4a4f684ba29a486bd89f3855b2350cc60f4d000000025b916ddb2941bd555e3a3300004d60003b28d5 (Nat.shiftLeft 0x68451b6330412f942c9f1689bb3211544e34799e07e20f6da86b836586900001cc0b0cf24dc845437180000000432858b800075c43fdc4898a2670609d448d154be28a4990d44a82946f2c0000e488000a52d52ee48cd42566705a34db680000000000000031b0a5bc00021c887719d0f5374ca32cfa64314a920878000208501cc07100004d1929b526f0ba70621097606757915e1ae4215dac9eb000114ecdb636755a940000500970792194c65060ce9656cac0aaabc8a476ce4d6e11a1a7d3224cc0c0eaa209c0000c24000033556117324402cccb980af309dc5bd13c9eb2cd62d4aa71e78ca0b914f12552000114c17c353412bd018f108d327db41e7d58dfc259774bf0848f3a03dd00006511c6b5b5fa6e20002a398000348200000002bcc00000001b97538e0000000130fda13544f50acaf1495db29c01b551600005b461902b3900005074000000052fb435200025130000000111fc0002b0d0001463c24a800001aaa97c0000000044cfa604b0c3dc55469b8a03600aa8cbce9026be4e050000ff9165b134b043ad151a369c03b44456a957638d1042 3292)) 6580)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x80002ab67816e7a221a0d768f2e00027cdb8180000629d2c459150ab4dee17be0aa7000006f8a322019a1513b000000000000115e40005ad76d032ef4b58bd4530bc1d5cfe7d652ac20c2000000000000000000000000000097b8a39800062dc3695c21495b9508508910d193d98f33eb9f4293288b3e3488b60d1a451e41bc49d74c1b5a3800000003827b242ae6dde8a22097bb3cee9810c8e861cda3a3669d2a7f1d02180000000000000027c63b53478eaf3a995457d2b186cc9f66590ba0fa000000000002b811b8c00000005fee0001988176c00000000000525862d800027bb00000000cedcad2362200000002252d18e031159547dec49f70c6a35d1e65679acfaaf19316bfe64927138d17585843a28ad817dd24e3b0121086d449f41567161a9a84d17a1d9f26f564fa70aac8d030d2702a00b56aac5d78e57c84c708b0a3e985f667d65c6d35621f7373827995cfd16c06b5191011c013c97def6081ed20218f575fc87eab2a3700d57f04fe931f9226327a8ced43db1af0e11e462f5650f29631de21c5d47fe48aa7b30745aa22a8b9ae602bd68bd (Nat.shiftLeft 0x62600008d4f27ca19e4f8629208f2c0004d7d0000827680bda0a74640000f4e80000000be7400037ff000000009da52035a1d272a52e232bb11b35129a53c0537a5644e8d7490a0dbee78e5e8ad936428c9d6cc9bf17858c1002985036c83d64d24c680e5894582d0271bce1c2418b5d17a7125318d848b17c8374a161d22ad5e0a49184383cd6d4b598a6ccd2efd1c3486d4135312e95acf533f5b1f0c8351ec61d786352c911819ab8938cc516cfd58f4f04949d6c4236e40364a1ec24765f32ffca6eb488707b02bb2152a782b45132261889a0d8ae8d2443b43b91638e9e42589d488a22cc6f1f158000456065200003a45af6a000109b102ea442a485ad4a8d66fb52c50a36c0b3346b4e1e55c242c00000001a1c00000000f6bc78e08d06c6c00021122d11abad2ea00001a110000000000000002e00000187dd6a17c0e45096f94d135cd021e921e82496c068f9d9fbccba16f853556fc87ce70eef2d53fe439c76b14df9d024d1f45d23284658d9ef0000000000000003d42000000022a9000147bd6f00000465e1a7cb03000047fc0000fcb32359a0960d 3288)) (Nat.shiftLeft (Nat.lor 0xcd6b2a98000000000000000ff5c0000000000000021100000000074705330a04b4862c71f5d83993550eef9073096d58850a195d696cab1069fdc8f825542bea0001e4d24d6b33cd5147abbc070e2ceb6d9b23d7011300000ef2972f56db1c240f0800012020af80390dcc3ad26eb8a0482a5763a4cd8000140ca3a60000c61167f4ada6549b6199826629657e610a5ed5eee09e0b788000213c000006334830000fe4000000004f78fb6c0001c5684e8c1a0338271c1abcb17535902512676dfee2991bed2b0135ba53edb132673688e6e59c04a7f414d83970d06932d65883c0501e5f5ca3e84403581a43a000000000008b0c00000002b07b56e000000029706f9c61440002bdb280e00000003cf700003c682e08000a0c0000000042040000000000040d100000000fd7041e0000000000000000000000228c000000011965a6f02300000000003dc2c471e01761127340f3d54221549114056bc80002350261044848c8cab81fc3ad4d2ce8efd30ed6a04000115b2542406a04e0ab550950000b7bc00052c95b0a5398000318683c6d7aa55906657aef086d (Nat.shiftLeft 0x273c43f262f28eea4b252b400000001fff2baab9fe93201e62cd8143400028b48b650369d15a032a74a0001817007c93170d102201f57b4bf195540cb34253a4fd2c4780d38578b5bbd6f8b6349712c565081894d6422988e2fc02b2075018f4250191d4dba99ca258c53323020000000546e53e40000a3c162400015600d3ecc053109097d23180db464ccd4228a92fe442e3ed442a3021571b293ad933d090c5d4f651deb4eb000133992fa57d20000cee0000511eaae0e34281c8f937dd55d60d735b64501600026b91d73250a507ca0100006add609e99da0f87f90a6fc1da34a13adf2efabab363861608096a0cd7780ba4276aca1bb425dc4cb25414289841e265cc00046bb56a81f5400000002e4304babc70000000000023a800005f4a0001990575d79b543a80000f2483566604000000000014c140228000196cd60080a80006a21119c5069cc37cac000000007020000ed112d6b2131d7e1afcb19895a9f4e93c80004f08a134bd20b54519e896f23a9caf800095445d55f769a8e77066ac486f186c48293fcd1a8c0a9049cf3347b1d40a000051bde3 3292)) 6584)) 13168)) 26332)) 52668)) 105336)) : ℕ).shiftRight (i.mul 15)).mod 32768

end Ref939.High.W.Mid.MENew
