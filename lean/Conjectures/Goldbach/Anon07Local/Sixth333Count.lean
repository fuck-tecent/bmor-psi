import Conjectures.Goldbach.Anon07Local.Base333

open Finset
namespace Sq333.Mom6

abbrev Pair := ℕ × ℕ
abbrev Row := Pair × Pair × Pair

def pairs (Y : ℕ) := (Icc 1 Y) ×ˢ (Icc 1 Y)
def rows (Y : ℕ) := pairs Y ×ˢ (pairs Y ×ˢ pairs Y)
def freq (p : Pair) : ℤ := ((p.1^2:ℕ):ℤ) - ((p.2^2:ℕ):ℤ)
def energy (x : Row) := freq x.1 + (freq x.2.1 + freq x.2.2)
def gap (p : Pair) := (p.1-p.2)+(p.2-p.1)
def loc (Y : ℕ) (p : Pair) :=
  if p.1 < p.2 then 2*Y - (p.1+p.2) else 2*Y + (p.1+p.2)

lemma box {Y : ℕ} {p : Pair} (hp : p ∈ pairs Y) :
    gap p ≤ Y ∧ loc Y p ≤ 4*Y := by
  simp only [pairs,mem_product,mem_Icc] at hp
  unfold gap loc
  split <;> omega

lemma decode {Y : ℕ} {p q : Pair} (hp : p ∈ pairs Y) (hq : q ∈ pairs Y)
    (hg : gap p = gap q) (hl : loc Y p = loc Y q) : p = q := by
  simp only [pairs,mem_product,mem_Icc] at hp hq
  unfold gap at hg
  unfold loc at hl
  apply Prod.ext <;> split_ifs at hl <;> omega

lemma signed {Y : ℕ} {p : Pair} (hp : p ∈ pairs Y) :
    ((gap p * loc Y p : ℕ) : ℤ) = freq p + ((gap p * (2*Y) : ℕ) : ℤ) := by
  simp only [pairs,mem_product,mem_Icc] at hp
  unfold gap loc freq
  split
  · rw [Nat.sub_eq_zero_of_le (by omega : p.1 ≤ p.2),zero_add]
    push_cast [Nat.cast_sub (by omega : p.1 ≤ p.2),Nat.cast_sub (by omega : p.1+p.2 ≤ 2*Y)]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega : p.2 ≤ p.1),add_zero]
    push_cast [Nat.cast_sub (by omega : p.2 ≤ p.1)]
    ring

lemma plane {Y : ℕ} {x : Row} (hx : x ∈ rows Y) (he : energy x = 0) :
    gap x.1 * loc Y x.1 + gap x.2.2 * loc Y x.2.2 + gap x.2.1 * loc Y x.2.1 =
      gap x.1 * (2*Y) + gap x.2.2 * (2*Y) + gap x.2.1 * (2*Y) := by
  simp only [rows,mem_product] at hx
  unfold energy at he
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, signed hx.1, signed hx.2.1, signed hx.2.2]
  omega

lemma sameBlock {m x y : ℕ} (h : x ≡ y [MOD m]) (he : x/m = y/m) : x = y := by
  rw [← Nat.mod_add_div x m, ← Nat.mod_add_div y m, show x % m = y % m from h, he]

lemma strip {m d x y a b : ℕ} (hd : m ∣ d)
    (h : d*x + a = d*y + b) : a ≡ b [MOD m] := by
  have hu : d*x ≡ d*y [MOD m] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]
  exact Nat.ModEq.add_left_cancel hu (congrArg (fun z => z % m) h)

lemma recover {D A B x y z x' y' z' : ℕ} (hd : 0 < D)
    (h : D*z+B*y+A*x = D*z'+B*y'+A*x')
    (hx : x / (D.gcd B / (D.gcd B).gcd A) = x' / (D.gcd B / (D.gcd B).gcd A))
    (hy : y / (D / D.gcd B) = y' / (D / D.gcd B)) :
    x = x' ∧ y = y' ∧ z = z' := by
  have h1 : A*x ≡ A*x' [MOD D.gcd B] := by
    have H : D*z+B*y ≡ D*z'+B*y' [MOD D.gcd B] := by
      unfold Nat.ModEq
      have hh (a b : ℕ) : D.gcd B ∣ D*a+B*b :=
        dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      rw [Nat.mod_eq_zero_of_dvd (hh _ _),Nat.mod_eq_zero_of_dvd (hh _ _)]
    exact Nat.ModEq.add_left_cancel H (congrArg (fun t => t % D.gcd B) h)
  have ex := sameBlock (h1.cancel_left_div_gcd (Nat.gcd_pos_of_pos_left _ hd)) hx
  subst x'
  have h2 := Nat.add_right_cancel h
  have ey := sameBlock ((strip (dvd_refl D) h2).cancel_left_div_gcd hd) hy
  subst y'
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h2)⟩

def step1 (D A B : ℕ) := D.gcd B / (D.gcd B).gcd A
def step2 (D B : ℕ) := D / D.gcd B

lemma step_prod (D A B : ℕ) :
    step1 D A B * step2 D B = D / (D.gcd B).gcd A := by
  unfold step1 step2
  by_cases hz : D = 0
  · simp [hz]
  have he := Nat.gcd_pos_of_pos_left B (Nat.pos_of_ne_zero hz)
  have hg := Nat.gcd_pos_of_pos_left A he
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))]

lemma span_bound {Y m : ℕ} (hm : m ≤ Y) :
    m*(4*Y/m+1) ≤ 5*Y := by
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (4*Y) m
  omega

lemma fiber_bound (Y D A B r : ℕ) (s : Finset Row) (hr : 0 < r)
    (hf : ∀ x ∈ s, x ∈ rows Y ∧ energy x = 0 ∧ gap x.1 = D ∧
      gap x.2.1 = A ∧ gap x.2.2 = B ∧ D / (D.gcd B).gcd A = r) :
    s.card ≤ 25*Y^2 / r := by
  by_cases hn : s.Nonempty
  · obtain ⟨x0,h0⟩ := hn
    obtain ⟨h0',_,hd0,_,_,hr'⟩ := hf x0 h0
    have hd : 0 < D := by have := Nat.div_le_self D ((D.gcd B).gcd A); omega
    have hdy : D ≤ Y := hd0 ▸ (box (mem_product.mp h0').1).1
    let u := step1 D A B
    let v := step2 D B
    have hu : u ≤ Y := (Nat.div_le_self _ _).trans ((Nat.le_of_dvd hd (Nat.gcd_dvd_left D B)).trans hdy)
    have hv : v ≤ Y := (Nat.div_le_self _ _).trans hdy
    have huv : u*v = r := (step_prod D A B).trans hr'
    let code (x : Row) := (loc Y x.2.1 / u, loc Y x.2.2 / v)
    have hc : s.card ≤ ((range (4*Y/u+1)) ×ˢ (range (4*Y/v+1))).card := by
      apply card_le_card_of_injOn code
      · intro x hx
        have hw := (hf x hx).1
        simp only [rows,mem_product] at hw
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (box hw.2.1).2)),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (box hw.2.2).2))⟩
      · intro x hx y hy hxy
        obtain ⟨hx',ex,dx,ax,bx,_⟩ := hf x hx
        obtain ⟨hy',ey,dy,ay,by',_⟩ := hf y hy
        have e₁ := plane hx' ex
        have e₂ := plane hy' ey
        rw [dx,ax,bx] at e₁
        rw [dy,ay,by'] at e₂
        obtain ⟨eu,ev,ew⟩ := recover hd (e₁.trans e₂.symm) (congrArg Prod.fst hxy)
          (congrArg Prod.snd hxy)
        simp only [rows,mem_product] at hx' hy'
        exact Prod.ext (decode hx'.1 hy'.1 (dx.trans dy.symm) ew)
          (Prod.ext (decode hx'.2.1 hy'.2.1 (ax.trans ay.symm) eu)
            (decode hx'.2.2 hy'.2.2 (bx.trans by'.symm) ev))
    rw [card_product,card_range,card_range] at hc
    refine hc.trans ((Nat.le_div_iff_mul_le hr).mpr ?_)
    rw [← huv]
    calc
      _ = (u*(4*Y/u+1))*(v*(4*Y/v+1)) := by ring
      _ ≤ (5*Y)*(5*Y) := Nat.mul_le_mul (span_bound hu) (span_bound hv)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp hn]

def common (x : Row) := ((gap x.1).gcd (gap x.2.2)).gcd (gap x.2.1)
def radius (x : Row) := gap x.1 / common x
def slot (x : Row) := (common x, gap x.2.1 / common x, gap x.2.2 / common x)
def major (Y : ℕ) := (rows Y).filter fun x =>
    energy x = 0 ∧ 0 < gap x.1 ∧ gap x.2.1 ≤ gap x.1 ∧ gap x.2.2 ≤ gap x.1

lemma decom (x : Row) : common x ∣ gap x.1 ∧ common x ∣ gap x.2.1 ∧ common x ∣ gap x.2.2 :=
  ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),Nat.gcd_dvd_right _ _,
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)⟩

lemma slot_bound (Y r : ℕ) (hr : 0 < r) :
    ((major Y).filter fun x => radius x = r).card ≤ 100*Y^3 := by
  let codes := (Icc 1 (Y/r)) ×ˢ (range (r+1) ×ˢ range (r+1))
  let s := (major Y).filter fun x => radius x = r
  have hm : ∀ x ∈ s, slot x ∈ codes := by
    intro x hx
    obtain ⟨hw,hxr⟩ := mem_filter.mp hx
    obtain ⟨hrow,_,hd,ha,hb⟩ := mem_filter.mp hw
    have hdY := (box (mem_product.mp hrow).1).1
    have hg : 0 < common x := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hd)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hg, (Nat.le_div_iff_mul_le hr).mpr ?_⟩,
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),mem_range.mpr (Nat.lt_succ_of_le ?_)⟩⟩
    · change common x * r ≤ Y
      rw [← hxr, radius, Nat.mul_div_cancel' (decom x).1]
      exact hdY
    · rw [← hxr]; exact Nat.div_le_div_right ha
    · rw [← hxr]; exact Nat.div_le_div_right hb
  have hf : ∀ c ∈ codes, (s.filter fun x => slot x = c).card ≤ 25*Y^2/r := by
    rintro ⟨g,a,b⟩ _
    apply fiber_bound Y (g*r) (g*a) (g*b) r _ hr
    intro x hx
    obtain ⟨hx',hc⟩ := mem_filter.mp hx
    obtain ⟨hw,hxr⟩ := mem_filter.mp hx'
    obtain ⟨hrow,he,_⟩ := mem_filter.mp hw
    simp only [slot,Prod.mk.injEq] at hc
    rw [← hc.1,← hc.2.1,← hc.2.2,← hxr,radius,Nat.mul_div_cancel' (decom x).1,
      Nat.mul_div_cancel' (decom x).2.1,Nat.mul_div_cancel' (decom x).2.2]
    exact ⟨hrow,he,rfl,rfl,rfl,rfl⟩
  have hi := card_le_mul_card_image_of_maps_to hm _ hf
  simp only [codes,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] at hi
  refine hi.trans ?_
  calc
    _ ≤ (25*Y^2/r)*(Y/r * (2*r * (2*r))) := by gcongr <;> omega
    _ = 4*(r*(25*Y^2/r))*(r*(Y/r)) := by ring
    _ ≤ 4*(25*Y^2)*Y := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
      (Nat.mul_div_le _ _)
    _ = _ := by ring

lemma major_bound (Y : ℕ) : (major Y).card ≤ 100*Y^4 := by
  have hm : ∀ x ∈ major Y, radius x ∈ Icc 1 Y := by
    intro x hx
    obtain ⟨hw,_,hd,_⟩ := mem_filter.mp hx
    have hg : 0 < common x := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hd)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd (decom x).1) hg,
      (Nat.div_le_self _ _).trans (box (mem_product.mp hw).1).1⟩
  have h := card_le_mul_card_image_of_maps_to hm (100*Y^3)
    (fun r hr => slot_bound Y r (mem_Icc.mp hr).1)
  simpa [Nat.card_Icc, mul_assoc, ← pow_succ] using h

def rotB (x : Row) : Row := (x.2.1,x.1,x.2.2)
def rotC (x : Row) : Row := (x.2.2,x.2.1,x.1)

def diag (Y : ℕ) := (Icc 1 Y).image (fun i => (i,i))

lemma count_all (Y : ℕ) (hy : 1 ≤ Y) :
    ((rows Y).filter (fun x => energy x = 0)).card ≤ 301 * Y^4 := by
  let D := diag Y ×ˢ (diag Y ×ˢ diag Y)
  have hD : D.card ≤ Y^3 := by
    have he : (diag Y).card ≤ Y :=
      (card_image_le).trans (by simp [Nat.card_Icc])
    unfold D
    rw [card_product,card_product,show Y^3 = Y*(Y*Y) by ring]
    exact Nat.mul_le_mul he (Nat.mul_le_mul he he)
  have hdiag (p : Pair) (hp : p ∈ pairs Y) (hg : gap p = 0) : p ∈ diag Y := by
    unfold gap at hg
    exact mem_image.mpr ⟨p.1,(mem_product.mp hp).1,Prod.ext rfl (by dsimp;omega)⟩
  have sub : (rows Y).filter (fun x => energy x = 0) ⊆
      D ∪ major Y ∪ (major Y).image rotB ∪ (major Y).image rotC := by
    intro x hx
    obtain ⟨hw,he⟩ := mem_filter.mp hx
    simp only [rows,mem_product] at hw
    simp only [mem_union]
    by_cases ha : 0 < gap x.1 ∧ gap x.2.1 ≤ gap x.1 ∧ gap x.2.2 ≤ gap x.1
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨(mem_filter.mp hx).1,he,ha⟩)))
    by_cases hb : 0 < gap x.2.1 ∧ gap x.1 ≤ gap x.2.1 ∧ gap x.2.2 ≤ gap x.2.1
    · refine .inl (.inr (mem_image.mpr ⟨rotB x,mem_filter.mpr ⟨?_,?_,hb⟩,rfl⟩))
      · exact mem_product.mpr ⟨hw.2.1, mem_product.mpr ⟨hw.1,hw.2.2⟩⟩
      · unfold energy rotB
        dsimp
        unfold energy at he
        omega
    by_cases hc : 0 < gap x.2.2 ∧ gap x.2.1 ≤ gap x.2.2 ∧ gap x.1 ≤ gap x.2.2
    · refine .inr (mem_image.mpr ⟨rotC x,mem_filter.mpr ⟨?_,?_,hc⟩,rfl⟩)
      · exact mem_product.mpr ⟨hw.2.2,mem_product.mpr ⟨hw.2.1,hw.1⟩⟩
      · unfold energy rotC
        dsimp
        unfold energy at he
        omega
    exact .inl (.inl (.inl (mem_product.mpr ⟨hdiag _ hw.1 (by omega),
      mem_product.mpr ⟨hdiag _ hw.2.1 (by omega),hdiag _ hw.2.2 (by omega)⟩⟩)))
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (major_bound Y))).trans ?_
  have hb : ((major Y).image rotB).card ≤ (major Y).card := card_image_le
  have hu := card_union_le D (major Y)
  have hm := major_bound Y
  have h := Nat.pow_le_pow_right hy (by decide : 3 ≤ 4)
  omega

end Sq333.Mom6
