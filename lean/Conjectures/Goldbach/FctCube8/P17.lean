import Conjectures.Goldbach.FctCube8.P16
import Conjectures.Goldbach.FctCube8.DyFast
import Conjectures.Goldbach.FctCube8.P09

/- DyMiddle -/
section Bundled_DyMiddle

namespace FctCube8.Tower.Dy
variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

theorem pack_byte (l : K) {m : ℕ} (h : m < base) : pack l m=(m:K) := by
  change digits l (63+1) m=_
  rw [digits_step,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,digits_zero,mul_zero,add_zero]

theorem middle_bound (pl : Place A l) (he : ep l=em l) {p X B a : ℕ}
    (hp : p<base) (hx : MulCert p X B 0 0 0) (ha : A.valuation p ≤ A.valuation l^a) :
    A.valuation (pack l B) ≤ A.valuation l^a := by
  have h := pack_mul_eq he hx
  rw [sub_self,mul_zero,sub_eq_zero,pack_byte l hp] at h
  rw [←h,map_mul]
  exact (mul_le_of_le_one_right zero_le ((A.valuation_le_one_iff _).mpr (pack_mem pl.hlt X))).trans ha

theorem two_bound (pl : Place A l) (he : ep l=em l) {X B : ℕ}
    (hx : MulCert 2 X B 0 0 0) :
    A.valuation (pack l B) ≤ A.valuation l^12 := by
  apply middle_bound pl he (by decide : 2<base) hx
  simpa only [Nat.cast_ofNat] using pl.htwo.ge

theorem four_bound (pl : Place A l) (he : ep l=em l) {X B : ℕ}
    (hx : MulCert 4 X B 0 0 0) :
    A.valuation (pack l B) ≤ A.valuation l^24 := by
  apply middle_bound pl he (by decide : 4<base) hx
  rw [Nat.cast_ofNat,show (4:K) = 2^2 by ring,map_pow,←pl.htwo,←pow_mul]

set_option maxHeartbeats 1500000 in
theorem level_7_2 (pl : Place A l) (he : ep l=em l) :
    A.valuation (pack l 128435922525347823159066590127827780634064820224014355068432402106385782018186373907206244536276537330106374) ≤ A.valuation l^12 := by
  apply two_bound pl he (X:=64217961262673911579533295063913890317032410112007177534216201053192891009093186953603122268138268665053187)
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem level_7_4 (pl : Place A l) (he : ep l=em l) :
    A.valuation (pack l 36695977864385092333435360546618107728888355193722475161531974619441526560772410702276784703772839873871876) ≤ A.valuation l^24 := by
  apply four_bound pl he (X:=9173994466096273083358840136654526932222088798430618790382993654860381640193102675569196175943209968467969)
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem level_9_2 (pl : Place A l) (he : ep l=em l) :
    A.valuation (pack l 36695977864385092336419299965539995938608153784282226099927764700312199941151110251004862369882869545828358) ≤ A.valuation l^12 := by
  apply two_bound pl he (X:=18347988932192546168209649982769997969304076892141113049963882350156099970575555125502431184941434772914179)
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem level_9_4 (pl : Place A l) (he : ep l=em l) :
    A.valuation (pack l 73391955728770184660902842255392439037474394912876194345053453675927522066024446733563437946358464780435460) ≤ A.valuation l^24 := by
  apply four_bound pl he (X:=18347988932192546165225710563848109759368598728219048586263363418981880516506111683390859486589616195108865)
  decide +kernel
end FctCube8.Tower.Dy

end Bundled_DyMiddle

/- FctDyBranch -/
section Bundled_FctDyBranch

namespace FctCube8.Tower.Dy.Place

variable {K : Type} [Field K] {A : ValuationSubring K} {l : K} (p : Place A l)
include p

theorem digit_value {x : K} (hx : x≠0) :
    ∃ n : ℤ, A.valuation x=A.valuation l^n ∧ A.valuation (x-l^n)<A.valuation l^n := by
  obtain ⟨n,hn⟩ := p.hexp x hx
  refine ⟨n,?_,hn⟩
  have h' : A.valuation (x-l^n)<A.valuation (l^n) := by rw [map_zpow₀]; exact hn
  have he := A.valuation.map_add_eq_of_lt_right h'
  rw [sub_add_cancel,map_zpow₀] at he
  exact he

theorem step {x : K} {n : ℕ} (hx : A.valuation x<A.valuation l^n) :
    A.valuation x ≤ A.valuation l^(n+1) := by
  by_cases h0 : x=0
  · rw [h0,map_zero];exact zero_le
  obtain ⟨m,hm,_⟩ := p.digit_value h0
  rw [hm,←zpow_natCast] at hx ⊢
  have hlt := (zpow_right_strictAnti₀ p.hpos p.hlt).lt_iff_gt.mp hx
  apply zpow_le_zpow_right_of_le_one₀ p.hpos p.hlt.le
  omega

theorem split_digit {x q : K} {n : ℕ}
    (h : A.valuation (x-q) ≤ A.valuation l^n) :
    A.valuation (x-q) ≤ A.valuation l^(n+1) ∨
    A.valuation (x-(q+l^n)) ≤ A.valuation l^(n+1) := by
  rcases h.eq_or_lt with he|hlt
  · right
    have h0 : x-q ≠ 0 := by
      intro hq
      rw [hq,map_zero] at he
      exact (pow_pos p.hpos n).ne he
    obtain ⟨m,hm,hstep⟩ := p.digit_value h0
    have hmn : m=(n:ℤ) := by
      apply (zpow_right_strictAnti₀ p.hpos p.hlt).injective
      change A.valuation l^m=A.valuation l^(n:ℤ)
      rw [zpow_natCast,←hm,he]
    rw [hmn,zpow_natCast,zpow_natCast] at hstep
    rw [←sub_sub]
    exact p.step hstep
  · exact Or.inl (p.step hlt)

theorem odd_obstruction {x r z : K} {k j : ℕ} (ho : k % 2=1) (hk : k<24+2*j)
    (hr : A.valuation r ≤ A.valuation l^j) (he : A.valuation (z-r^2)=A.valuation l^k)
    (hx : x^2=z) : False := by
  let v := A.valuation
  let d := x-r
  have heq : v d*v (d+2*r) = v l^k := by
    rw [←map_mul,show d*(d+2*r)=z-r^2 by dsimp [d]; rw [←hx];ring]
    exact he
  have h2 : v (2*r) ≤ v l^(12+j) := by
    rw [map_mul,pow_add]
    change A.valuation 2*A.valuation r ≤ A.valuation l ^ 12 * A.valuation l ^ j
    rw [p.htwo]
    exact mul_le_mul_of_nonneg_left hr zero_le
  have hd : v l^(12+j)<v d := by
    by_contra! hn
    have hle := mul_le_mul hn (v.map_add_le hn h2) zero_le zero_le
    rw [heq,←pow_add] at hle
    exact (pow_lt_pow_right_of_lt_one₀ p.hpos p.hlt
      (by omega : k<12+j+(12+j))).not_ge hle
  rw [v.map_add_eq_of_lt_left (h2.trans_lt hd)] at heq
  have hd0 : d≠0 := by
    intro h0
    rw [h0,map_zero] at hd
    exact (zero_le).not_gt hd
  obtain ⟨n,hn,_⟩ := p.digit_value hd0
  change A.valuation d * A.valuation d=A.valuation l^k at heq
  rw [hn,←zpow_add₀ p.hpos.ne',←zpow_natCast] at heq
  have hnk := (zpow_right_strictAnti₀ p.hpos p.hlt).injective heq
  omega

end FctCube8.Tower.Dy.Place

end Bundled_FctDyBranch

/- FctDyCharts -/
section Bundled_FctDyCharts

namespace FctCube8.Tower.Dy
variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

private theorem scale_quart {c d b x y z u : K} (hu : u ≠ 0)
    (he : z^2=c*x^4+b*x^2*y^2+d*y^4) :
    (u*z)^2 = (c/u^2)*(u*x)^4+b*(u*x)^2*y^2+(d*u^2)*y^4 := by
  rw [mul_pow,he]
  field_simp

private theorem chart_quart {c d b x y z : K} (hy : y ≠ 0)
    (he : z^2=c*x^4+b*x^2*y^2+d*y^4) :
    (z/y^2)^2 = quart c b d (x/y) := by
  rw [div_pow,he]
  unfold quart
  field_simp

theorem charts {c a γ x y z : K} (pl : Place A l) (n : ℕ)
    (hn : x ≠ 0 ∨ y ≠ 0) (he : z^2=c*x^4+(a*γ)*x^2*y^2+(a*γ^2/c)*y^4) :
    (∃ x y : K, A.valuation x ≤ 1 ∧
      y^2=quart (c/l^(2*n)) (a*γ) (a*γ^2/(c/l^(2*n))) x) ∨
    (∃ x y : K, A.valuation x ≤ A.valuation l ∧
      y^2=quart (a*γ^2/(c/l^(2*n))) (a*γ) (c/l^(2*n)) x) := by
  have hu := pow_ne_zero n (A.valuation.pos_iff.mp pl.hpos)
  have hs := scale_quart hu he
  have h2 : (l^n)^2=l^(2*n) := by rw [←pow_mul,Nat.mul_comm]
  rw [h2,show (a*γ^2/c)*l^(2*n)=a*γ^2/(c/l^(2*n)) by
    rw [div_div_eq_mul_div]; simp only [div_eq_mul_inv]; ring] at hs
  rcases le_or_gt (A.valuation (l^n*x)) (A.valuation y) with h|h
  · left
    have hy : y ≠ 0 := by
      intro hy
      have hx := hn.resolve_right (not_not.mpr hy)
      exact (A.valuation.pos_iff.mpr (mul_ne_zero hu hx)).not_ge (by rwa [hy,map_zero] at h)
    refine ⟨l^n*x/y,l^n*z/y^2,?_,chart_quart hy hs⟩
    rw [map_div₀]
    exact (div_le_one₀ (A.valuation.pos_iff.mpr hy)).mpr h
  · right
    have hx : 0 < A.valuation (l^n*x) := lt_of_le_of_lt zero_le h
    refine ⟨y/(l^n*x),l^n*z/(l^n*x)^2,?_,chart_quart (A.valuation.pos_iff.mp hx) ?_⟩
    · have hl : A.valuation (y/(l^n*x)) < A.valuation l^0 := by
        rw [map_div₀,pow_zero]
        exact (div_lt_one₀ hx).mpr h
      simpa only [zero_add,pow_one] using pl.step hl
    · rw [hs]
      ring

end FctCube8.Tower.Dy

end Bundled_FctDyCharts

/- DyRow -/
section Bundled_DyRow

namespace FctCube8.Tower.Dy
variable {K : Type} [Field K] {A : ValuationSubring K} {l c a γ x y z : K}
    {n D B C : ℕ}

theorem Row.exclude (row : Row A l c a γ n D B C) (pl : Place A l)
    (direct : ∀ x y : K, A.valuation (x-pack l 0) ≤ A.valuation l^0 →
      A.valuation (y^2-quart (pack l D) (pack l B) (pack l C) x) ≤ A.valuation l^48 → False)
    (reverse : ∀ x y : K, A.valuation (x-pack l 0) ≤ A.valuation l^1 →
      A.valuation (y^2-quart (pack l C) (pack l B) (pack l D) x) ≤ A.valuation l^48 → False)
    (hn : x≠0 ∨ y≠0) (he : z^2=c*x^4+(a*γ)*x^2*y^2+(a*γ^2/c)*y^4) : False := by
  have h0 : pack l 0=0 := digits_zero l 64
  rcases charts pl n hn he with ⟨r,s,hr,hs⟩ | ⟨r,s,hr,hs⟩
  · apply direct r s
    · rw [h0,sub_zero,pow_zero]; exact hr
    · rw [hs]; exact approx_quart pl row.hd row.hb row.hc hr
  · apply reverse r s
    · rw [h0,sub_zero,pow_one]; exact hr
    · rw [hs]; exact approx_quart pl row.hc row.hb row.hd (hr.trans pl.hlt.le)

end FctCube8.Tower.Dy

end Bundled_DyRow

/- FctDyTree -/
section Bundled_FctDyTree

namespace FctCube8.Tower.Dy
variable {K : Type} [Field K] {A : ValuationSubring K} {l : K}

abbrev LeafEval (A : ValuationSubring K) (l : K) : Prop :=
  ∀ {D B C q k j R U t u v : ℕ}, IdCert D B C q k j R U t u v → k<48 → U % 2=1 →
    A.valuation (quart (pack l D) (pack l B) (pack l C) (pack l q) -
      (l^j * pack l R)^2) = A.valuation l^k

private theorem block_tip {D B C a q n r k j R U t u v : ℕ} (pl : Place A l)
    (hcert : LeafEval A l) (hb : A.valuation (pack l B) ≤ A.valuation l^a)
    (h : LeafCert D B C a q n r k j R U t u v) (x y : K)
    (hx : A.valuation (x-pack l q) ≤ A.valuation l^n)
    (hy : A.valuation (y^2 - quart (pack l D) (pack l B) (pack l C) x) ≤
      A.valuation l^48) : False := by
  obtain ⟨ho,hk,h48,hr,hq,hU,hgap,hid⟩ := h
  have hd := (A.valuation_le_one_iff _).mpr (pack_mem pl.hlt D)
  have hh := variation (c:=pack l C) pl hd hb hx (pack_bound pl hr hq) hgap
  have hh' := A.valuation.map_add_lt
    (hy.trans_lt (pow_lt_pow_right_of_lt_one₀ pl.hpos pl.hlt h48)) hh
  rw [sub_add_sub_cancel] at hh'
  have he := hcert hid h48 hU
  rw [←he] at hh'
  have hy' := A.valuation.map_add_eq_of_lt_right hh'
  rw [sub_add_sub_cancel,he] at hy'
  have hv : A.valuation (l^j * pack l R) ≤ A.valuation l^j := by
    rw [map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le
      ((A.valuation_le_one_iff _).mpr (pack_mem pl.hlt R))
  exact pl.odd_obstruction ho hk hv hy' rfl

theorem Tree.block {T : Tree} {D B C a q n : ℕ} (pl : Place A l)
    (hcert : LeafEval A l) (hb : A.valuation (pack l B) ≤ A.valuation l^a)
    (h : T.check D B C a q n=true) :
    ∀ x y : K, A.valuation (x-pack l q) ≤ A.valuation l^n →
      A.valuation (y^2 - quart (pack l D) (pack l B) (pack l C) x) ≤
        A.valuation l^48 → False := by
  induction T generalizing q n with
  | tip r k j R U t u v =>
    rw [Tree.check,decide_eq_true_eq] at h
    exact block_tip pl hcert hb h
  | fork left right il ir =>
    rw [Tree.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn,hq⟩,hl⟩,hr⟩ := h
    intro x y hx hy
    rcases pl.split_digit hx with h|h
    · exact il hl x y h hy
    · exact ir hr x y (by rw [pack_succ hn hq]; exact h) hy

end FctCube8.Tower.Dy

end Bundled_FctDyTree

/- DyApply -/
section Bundled_DyApply

namespace FctCube8.Tower.Dy
variable {K : Type} [Field K] {A : ValuationSubring K} {l c a γ x y z : K}
    {n D B C m : ℕ} {S T : Tree}

def WeightBound : Prop :=
  ∀ {n k s : ℕ}, k≤64 → s<32 → Mask k s n → wt n ≤ k*(2^s-1)

theorem Row.checked (bound : WeightBound) (pl : Place A l) (hpoly : ep l=em l)
    (row : Row A l c a γ n D B C) (hb : A.valuation (pack l B) ≤ A.valuation l^m)
    (hd : S.quick D B C m 0 0=true) (hr : T.quick C B D m 0 1=true)
    (hn : x≠0 ∨ y≠0) (he : z^2=c*x^4+(a*γ)*x^2*y^2+(a*γ^2/c)*y^4) : False := by
  have hleaf : LeafEval A l := by
    intro D' B' C' q k j R U t u v h hk hU
    exact leaf_value pl hpoly h hk hU
  exact row.exclude pl
    (Tree.block pl hleaf hb (Tree.quick_imp bound hd))
    (Tree.block pl hleaf hb (Tree.quick_imp bound hr)) hn he

end FctCube8.Tower.Dy

end Bundled_DyApply

/- DyWt -/
section Bundled_DyWt

namespace FctCube8.Tower.Dy

private theorem mask_step (k u : ℕ) :
    (base^(k+1)-1)/(base-1)*u=u+base*((base^k-1)/(base-1)*u) := by
  have hbase : 0 < base - 1 := by decide
  have hpow (i : ℕ) : base^(i+1)-1=(base-1)+base*(base^i-1) := by
    rw [pow_succ',Nat.mul_sub,Nat.mul_one]
    have hge := Nat.mul_le_mul_left base (show 1≤base^i from pow_pos (by decide : 0<base) i)
    rw [Nat.mul_one] at hge
    unfold base at *
    omega
  have hdvd : base-1 ∣ base^k-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hpow]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)
  have hpre : base^(k+1)-1=(base-1)+(base-1)*(base*((base^k-1)/(base-1))) := by
    rw [hpow, ← mul_assoc, mul_comm (base-1) base, mul_assoc, Nat.mul_div_cancel' hdvd]
  rw [hpre, Nat.add_mul_div_left _ _ hbase, Nat.div_self hbase, add_mul, one_mul, mul_assoc]

private theorem weight_digits_bound {n r k u : ℕ} (hk : k≤r) (hu : u<base)
    (h : n &&& ((base^k-1)/(base-1)*u) = n) :
    digits (1:ℕ) r n ≤ k*u := by
  induction k generalizing r n with
  | zero =>
    simp at h
    rw [← h, digits_zero]
    exact Nat.zero_le _
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [mask_step] at h
      have hm := congrArg (fun w : ℕ => w % base) h
      have hd := congrArg (fun w : ℕ => w/base) h
      have hmod (x y : ℕ) : (x &&& y) % base=(x % base) &&& (y % base) :=
        Nat.and_mod_two_pow (n := 32)
      have hdiv (x y : ℕ) : (x &&& y)/base=(x/base) &&& (y/base) :=
        Nat.and_div_two_pow (n := 32)
      rw [hmod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu] at hm
      rw [hdiv, Nat.add_mul_div_left _ _ (by decide : 0<base),
        Nat.div_eq_of_lt hu, zero_add] at hd
      have h0 : n % base≤u := hm.symm.le.trans Nat.and_le_right
      rw [digits_step, Nat.cast_id, one_mul, Nat.succ_mul, add_comm (k*u)]
      exact Nat.add_le_add h0 (ih (by omega) hd)

theorem wt_bound {n k s : ℕ} (hk : k≤64) (hs : s<32)
    (h : n &&& (((base^k-1)/(base-1))*(2^s-1))=n) : wt n ≤ k*(2^s-1) := by
  have h2 : 2^s < base := Nat.pow_lt_pow_right (by decide : 1 < 2) hs
  exact weight_digits_bound hk ((Nat.sub_le (2^s) 1).trans_lt h2) h

end FctCube8.Tower.Dy

end Bundled_DyWt

/- DyZipCore -/
section Bundled_DyZipCore

namespace FctCube8.Tower.Dy.Compact
inductive Plan where
  | t (tag : ℕ)
  | f (p q : Plan)

def spread (z : ℕ) : ℕ :=
  let z := (z ||| (z <<< 248)) &&& 29526982755515629833010601177215416502583846089738343830061683922017848058183935
  let z := (z ||| (z <<< 124)) &&& 591030092945917188184185601502154207077932970395541442950577965838816145190262313176702416360817548991329593322373135
  let z := (z ||| (z <<< 62)) &&& 2180516172886820671766177442253197040704169163470147752507242256739534809274136308018612499531475791509364330267552327655504223043321859
  let z := (z ||| (z <<< 31)) &&& 3121748551042830955846434448392195761173861469553377210925551749450926617608515916953419850934372115559970022585814835838873106672153732883415041
  z

def inv48 : ℕ := 49385124269261335152865643593055212987416570257431373457307157609966690947324259135501975232810197279516462980732893025786553654042606310996880588373146638059683996942719410345553362320729801537588465370943111708824842499602443322189530262865374412917891480438890747445184991452925619747623149903590753794810077193440300118145603089533965823866846946711338621876302376310090731210963388004340642853905034450311634053405806594430665030605518161570214969352
def lanes : ℕ := (base^64-1)/(base-1)

def restore (D B C q tag : ℕ) : Tree :=
  let r := tag &&& 31
  let k := (tag >>> 5) &&& 63
  let j := (tag >>> 11) &&& 15
  let R := spread (tag >>> 15)
  let H := D*q^4+B*q^2+C
  let J := base^(2*j)*R^2
  let t := ((H*inv48+lanes*1048576-(J*inv48) % base^64) >>> 4) &&& (((base^k-1)/(base-1))*15)
  let Z := H+em base*t+lanes*32768-J-ep base*t
  let h := lanes-((Z >>> 15) &&& lanes)
  let U := (Z >>> (32*k)) &&& (lanes*15)
  let u := h*2047
  let v := ((Z >>> 4) &&& (lanes*2047))-h
  .tip r k j R U t u v

def Plan.inflate (D B C : ℕ) : Plan → ℕ → ℕ → Tree
  | .t tag,q,_ => restore D B C q tag
  | .f p s,q,n => .fork (p.inflate D B C q (n+1)) (s.inflate D B C (q+base^n) (n+1))

def test (D B C a : ℕ) (p q : Plan) : Bool :=
  (p.inflate D B C 0 0).quick D B C a 0 0 &&
  (q.inflate C B D 0 1).quick C B D a 0 1

theorem exclude {K : Type} [Field K] {A : ValuationSubring K} {l c a γ x y z : K}
    {n D B C m : ℕ} {p q : Plan}
    (pl : Place A l) (hpoly : ep l=em l) (row : Row A l c a γ n D B C)
    (hb : A.valuation (pack l B) ≤ A.valuation l^m)
    (ht : test D B C m p q=true)
    (hn : x≠0 ∨ y≠0) (he : z^2=c*x^4+(a*γ)*x^2*y^2+(a*γ^2/c)*y^4) : False := by
  exact row.checked (@wt_bound) pl hpoly hb (Bool.and_eq_true_iff.mp ht).1
    (Bool.and_eq_true_iff.mp ht).2 hn he

end FctCube8.Tower.Dy.Compact

end Bundled_DyZipCore

/- DyZip72 -/
section Bundled_DyZip72

namespace FctCube8.Tower.Dy.Compact
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_2_4 : test 119261928035755692679583092613166362542201815302917789845995125901681856261709840619983338206024987094024197 128435922525347823159066590127827780634064820224014355068432402106385782018186373907206244536276537330106374 55043966796577638497169101400542105026070350591627255381428584145529327377816308101648883029368095031427082 12
    (.f (.f (.f (.f (.f (.t 438896) (.t 45668)) (.f (.t 244323) (.t 47715))) (.f (.t 500194) (.t 106978))) (.f (.t 364897) (.t 233825))) (.f (.t 360672) (.t 229600)))
    (.f (.t 360688) (.t 360673)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_2_8 : test 100913939116379068730380165779635001304814007208807089247934548752971921594502923490141812273821479453327371 128435922525347823159066590127827780634064820224014355068432402106385782018186373907206244536276537330106374 91739944669506678968320223439359691516823062484229089390322304234606293830979923803113564955719012011999238 12
    (.f (.f (.f (.f (.f (.t 438896) (.t 45668)) (.f (.t 244323) (.t 47715))) (.f (.t 500194) (.t 106978))) (.f (.t 364897) (.t 233825))) (.f (.t 360672) (.t 229600)))
    (.f (.t 360688) (.t 360673)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ck_7_2_12 : test 91739944639602860467416775231931702556020126654123010191637143122963922633767902350899618605867507789070345 128435922525347823159066590127827780634064820224014355068432402106385782018186373907206244536276537330106374 1621089249430266522623704756259383512999894559660158865607464748349134005600262 12
    (.f (.f (.f (.f (.f (.f (.f (.f (.t 635760) (.f (.t 4830119) (.f (.t 29996007) (.f (.t 13218855) (.f (.t 46773351) (.t 113882215)))))) (.t 635686)) (.t 1159909)) (.f (.t 766628) (.t 242340))) (.f (.t 244323) (.t 178787))) (.f (.f (.t 827938) (.t 303650)) (.f (.t 434722) (.t 959010)))) (.f (.f (.t 692705) (.t 168417)) (.f (.t 37345) (.t 561633)))) (.f (.f (.f (.t 164256) (.t 2261408)) (.f (.t 2785696) (.t 688544))) (.f (.f (.t 557472) (.t 2654624)) (.f (.t 2130336) (.t 33184)))))
    (.f (.f (.f (.f (.f (.t 63079088) (.t 63079077)) (.f (.t 29524708) (.t 96633572))) (.f (.t 12747363) (.t 12747363))) (.f (.f (.t 4358690) (.t 4358690)) (.f (.t 4358690) (.t 4358690)))) (.f (.f (.t 164321) (.t 164321)) (.f (.t 164321) (.t 164321)))) = true := by decide +kernel
end FctCube8.Tower.Dy.Compact

end Bundled_DyZip72

/- K12Tuple -/
section Bundled_K12Tuple

namespace FctCube8.K12.Coeff
open Tower
abbrev V3 := ℤ × ℤ × ℤ
abbrev V6 := V3 × V3
abbrev V := V6 × V6

def ad3 (a b : V3) : V3 := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def ml3 (a b : V3) : V3 :=
  (a.1*b.1+2*(a.2.1*b.2.2+a.2.2*b.2.1),
   a.1*b.2.1+a.2.1*b.1+2*(a.2.2*b.2.2),
   a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1)
def ad6 (a b : V6) : V6 := (ad3 a.1 b.1,ad3 a.2 b.2)
def ml6 (a b : V6) : V6 :=
  (ad3 (ml3 a.1 b.1) (ml3 (-1,1,0) (ml3 a.2 b.2)),
   ad3 (ml3 a.1 b.2) (ml3 a.2 b.1))
def ad (a b : V) : V := (ad6 a.1 b.1,ad6 a.2 b.2)
def ml (a b : V) : V :=
  (ad6 (ml6 a.1 b.1) (ml6 ((0,1,-1),(2,0,0)) (ml6 a.2 b.2)),
   ad6 (ml6 a.1 b.2) (ml6 a.2 b.1))
def sc3 (k : ℤ) (a : V3) : V3 := (k*a.1,k*a.2.1,k*a.2.2)
def sc6 (k : ℤ) (a : V6) : V6 := (sc3 k a.1,sc3 k a.2)
def sc (k : ℤ) (a : V) : V := (sc6 k a.1,sc6 k a.2)

variable {L : Type} [Field L]
def ev3 (r : L) (a : V3) : L := (a.1:L)+a.2.1*r+a.2.2*r^2
def ev6 (r s : L) (a : V6) : L := ev3 r a.1+ev3 r a.2*s
def ev (r s w : L) (a : V) : L := ev6 r s a.1+ev6 r s a.2*w

variable {r s w : L}
theorem ad3_ev (r : L) (a b : V3) : ev3 r (ad3 a b)=ev3 r a+ev3 r b := by
  simp only [ev3,ad3,Int.cast_add];ring
theorem ad6_ev (r s : L) (a b : V6) : ev6 r s (ad6 a b)=ev6 r s a+ev6 r s b := by
  simp only [ev6,ad6,ad3_ev];ring
theorem ad_ev (r s w : L) (a b : V) : ev r s w (ad a b)=ev r s w a+ev r s w b := by
  simp only [ev,ad,ad6_ev];ring
theorem sc3_ev (r : L) (k : ℤ) (a : V3) : ev3 r (sc3 k a)=k*ev3 r a := by
  simp only [ev3,sc3,Int.cast_mul];ring
theorem sc6_ev (r s : L) (k : ℤ) (a : V6) : ev6 r s (sc6 k a)=k*ev6 r s a := by
  simp only [ev6,sc6,sc3_ev];ring
theorem sc_ev (r s w : L) (k : ℤ) (a : V) : ev r s w (sc k a)=k*ev r s w a := by
  simp only [ev,sc,sc6_ev];ring

theorem ml3_ev (hr : r^3=2) (a b : V3) : ev3 r (ml3 a b)=ev3 r a*ev3 r b := by
  simp only [ev3,ml3,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(a.2.1*(b.2.2:L)+a.2.2*(b.2.1:L)+r*a.2.2*b.2.2)*hr

theorem ml6_ev (hr : r^3=2) (hs : s^2=r-1) (a b : V6) :
    ev6 r s (ml6 a b)=ev6 r s a*ev6 r s b := by
  have hu : ev3 r (-1,1,0)=r-1 := by simp [ev3];ring
  simp only [ev6,ml6,ad3_ev,ml3_ev hr,hu]
  linear_combination -(ev3 r a.2*ev3 r b.2)*hs

theorem ml_ev (hr : r^3=2) (hs : s^2=r-1) (hw : w^2=r-r^2+2*s) (a b : V) :
    ev r s w (ml a b)=ev r s w a*ev r s w b := by
  have hu : ev6 r s ((0,1,-1),(2,0,0))=r-r^2+2*s := by simp [ev6,ev3];ring
  simp only [ev,ml,ad6_ev,ml6_ev hr hs,hu]
  linear_combination -(ev6 r s a.2*ev6 r s b.2)*hw

end FctCube8.K12.Coeff

end Bundled_K12Tuple

/- K12Powers -/
section Bundled_K12Powers

namespace FctCube8.K12.Coeff
open Tower
variable {L : Type} [Field L] {r s w x : L}
variable (hr : r^3=2) (hs : s^2=r-1) (hw : w^2=r-r^2+2*s)
variable (hx : 2*x=2+r-r^2+(2+r+r^2)*s-r*s*w)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p0 : V := (((1,0,0),(0,0,0)),((0,0,0),(0,0,0)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p1 : V := (((2,1,-1),(2,1,1)),((0,0,0),(0,-1,0)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p2 : V := (((0,12,-4),(12,4,0)),((0,0,-2),(4,-4,-2)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p3 : V := (((-72,72,12),(40,56,-24)),((-16,20,-16),(16,-4,-28)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p4 : V := (((-640,112,416),(-224,512,-64)),((-320,160,16),(-64,128,-176)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p5 : V := (((-1568,-3168,3952),(-4000,2208,1648)),((-2432,-192,1376),(-1856,1216,-400)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p6 : V := (((28928,-39552,15168),(-21632,-8128,24000)),((-3648,-14720,12416),(-17344,2880,5568)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p7 : V := (((421248,-194176,-102272),(62976,-216960,150144)),((122368,-144896,30144),(-71552,-59904,77376)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p8 : V := (((2502656,675840,-2072320),(2193408,-1645568,4096)),((1483776,-536576,-546816),(351232,-874496,398336)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p9 : V := (((-2084352,20344320,-14648832),(19030528,-2266624,-9825792)),((7043072,4040704,-7827456),(8193536,-5380096,-1251328)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p10 : V := (((-189818880,167733248,-12701696),(52684800,88584192,-101831680)),((-27271168,77655040,-45334528),(60454912,1489920,-40991744)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p11 : V := (((-1838936064,383498240,857987072),(-724815872,1084616704,-396580864)),((-763336704,535511040,51646464),(71448576,372606976,-348966912)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p12 : V := (((-6393962496,-7291453440,9833250816),(-11090919424,5388107776,2745753600)),((-6154731520,344186880,3584180224),(-3368583168,3764510720,-904806400)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p13 : V := (((57297092608,-101985296384,44934619136),(-66845982720,-16714506240,55540899840)),((-12923797504,-32585728000,33910816768),(-40195031040,14066016256,13972750336)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p24 : V := (((-983693052440169414656,1146508278086523420672,-290294526105656229888),(547356160962242543616,401667585393492492288,-663612810623428067328)),((-24579951026046500864,452637130075391655936,-343776210740611907584),(435087385800833236992,-69199607564525895680,-219168587852093063168)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p25 : V := (((-12109293807516325511168,4471849683972370989056,4079076547991902879744),(-2845117154381105463296,6746327209159694483456,-3562234480566460219392)),((-4210884551422127374336,3877915898615892541440,-425223523513061605376),(1319387799855311093760,1911860286459649982464,-2348627689587947339776)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p26 : V := (((-60189501921496058036224,-30595660624032375504896,62200843827834636992512),(-66643645643585052737536,43404130083803746009088,7533066852452412686336)),((-42342426705730367127552,9994133899442906988544,18741658053012346634240),(-15556737801006971092992,24644157758250365747200,-9760048276376284823552)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def p50 : V := (((878396261059604614005974959876682562635038720,-300096609667237355715272378588826258047500288,-315168132789540099239940626168458973370384384),(230521501899271698015286256744436876647071744,-493909795205174994286156219823075008312246272,246797017895895528161718836558616565355905024)),((315297593868572075186617252625225071038824448,-277033217257061073375406894080742009857900544,21256372503283303062561998053565484528304128),(-85540102433683289481645811255662646921265152,-145646553088887369044686280350097698669461504,169486633626416675442960200588957898904698880)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p0 (r s w : L) : ev r s w p0=1 := by simp [p0,ev,ev6,ev3]
include hx in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p1 : ev r s w p1=2*x := by
  rw [hx]
  simp [p1,ev,ev6,ev3]
  ring
include hr hs hw hx

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p2 : ev r s w p2=(2*x)^2 := by
  rw [show p2=ml p1 p1 by decide +kernel,ml_ev hr hs hw,ev_p1 hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p3 : ev r s w p3=(2*x)^3 := by
  rw [show p3=ml p1 p2 by decide +kernel,ml_ev hr hs hw,ev_p1 hx,ev_p2 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p4 : ev r s w p4=(2*x)^4 := by
  rw [show p4=ml p2 p2 by decide +kernel,ml_ev hr hs hw,ev_p2 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p5 : ev r s w p5=(2*x)^5 := by
  rw [show p5=ml p2 p3 by decide +kernel,ml_ev hr hs hw,ev_p2 hr hs hw hx,ev_p3 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p6 : ev r s w p6=(2*x)^6 := by
  rw [show p6=ml p3 p3 by decide +kernel,ml_ev hr hs hw,ev_p3 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p7 : ev r s w p7=(2*x)^7 := by
  rw [show p7=ml p3 p4 by decide +kernel,ml_ev hr hs hw,ev_p3 hr hs hw hx,ev_p4 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p8 : ev r s w p8=(2*x)^8 := by
  rw [show p8=ml p4 p4 by decide +kernel,ml_ev hr hs hw,ev_p4 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p9 : ev r s w p9=(2*x)^9 := by
  rw [show p9=ml p4 p5 by decide +kernel,ml_ev hr hs hw,ev_p4 hr hs hw hx,ev_p5 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p10 : ev r s w p10=(2*x)^10 := by
  rw [show p10=ml p5 p5 by decide +kernel,ml_ev hr hs hw,ev_p5 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p11 : ev r s w p11=(2*x)^11 := by
  rw [show p11=ml p5 p6 by decide +kernel,ml_ev hr hs hw,ev_p5 hr hs hw hx,ev_p6 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p12 : ev r s w p12=(2*x)^12 := by
  rw [show p12=ml p6 p6 by decide +kernel,ml_ev hr hs hw,ev_p6 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p13 : ev r s w p13=(2*x)^13 := by
  rw [show p13=ml p6 p7 by decide +kernel,ml_ev hr hs hw,ev_p6 hr hs hw hx,ev_p7 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p24 : ev r s w p24=(2*x)^24 := by
  rw [show p24=ml p12 p12 by decide +kernel,ml_ev hr hs hw,ev_p12 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p25 : ev r s w p25=(2*x)^25 := by
  rw [show p25=ml p12 p13 by decide +kernel,ml_ev hr hs hw,ev_p12 hr hs hw hx,ev_p13 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p26 : ev r s w p26=(2*x)^26 := by
  rw [show p26=ml p13 p13 by decide +kernel,ml_ev hr hs hw,ev_p13 hr hs hw hx]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_p50 : ev r s w p50=(2*x)^50 := by
  rw [show p50=ml p25 p25 by decide +kernel,ml_ev hr hs hw,ev_p25 hr hs hw hx]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def combo (c : V) : V :=
  ad (sc (c.1.1.1*2048) p0) (ad (sc (c.1.1.2.1*1024) p1) (ad (sc (c.1.1.2.2*512) p2) (ad (sc (c.1.2.1*256) p3) (ad (sc (c.1.2.2.1*128) p4) (ad (sc (c.1.2.2.2*64) p5) (ad (sc (c.2.1.1*32) p6) (ad (sc (c.2.1.2.1*16) p7) (ad (sc (c.2.1.2.2*8) p8) (ad (sc (c.2.2.1*4) p9) (ad (sc (c.2.2.2.1*2) p10) (sc (c.2.2.2.2*1) p11)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def horner (x : L) (c : V) : L :=
  (c.1.1.1:L) + x*((c.1.1.2.1:L) + x*((c.1.1.2.2:L) + x*((c.1.2.1:L) + x*((c.1.2.2.1:L) + x*((c.1.2.2.2:L) + x*((c.2.1.1:L) + x*((c.2.1.2.1:L) + x*((c.2.1.2.2:L) + x*((c.2.2.1:L) + x*((c.2.2.2.1:L) + x*((c.2.2.2.2:L))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ev_combo (c : V) : ev r s w (combo c)=(2:L)^11 * horner x c := by
  simp only [combo,ad_ev,sc_ev,ev_p0,ev_p1 hx,ev_p2 hr hs hw hx,ev_p3 hr hs hw hx,ev_p4 hr hs hw hx,ev_p5 hr hs hw hx,ev_p6 hr hs hw hx,ev_p7 hr hs hw hx,ev_p8 hr hs hw hx,ev_p9 hr hs hw hx,ev_p10 hr hs hw hx,ev_p11 hr hs hw hx,horner]
  push_cast
  ring

end FctCube8.K12.Coeff

end Bundled_K12Powers

/- K12Approx -/
section Bundled_K12Approx

namespace FctCube8.K12.Coeff
open Tower.Dy
variable {L : Type} [Field L] {A : ValuationSubring L} {r s w x : L}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def unpack (n : ℕ) : V := ((((n % base:ℕ),(n/base^1 % base:ℕ),(n/base^2 % base:ℕ)),((n/base^3 % base:ℕ),(n/base^4 % base:ℕ),(n/base^5 % base:ℕ))),(((n/base^6 % base:ℕ),(n/base^7 % base:ℕ),(n/base^8 % base:ℕ)),((n/base^9 % base:ℕ),(n/base^10 % base:ℕ),(n/base^11 % base:ℕ))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem horner_ad (x : L) (c d : V) :
    horner x (ad c d) = horner x c + horner x d := by
  simp only [horner,ad,ad6,ad3,Int.cast_add];ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem horner_sc (x : L) (k : ℤ) (c : V) :
    horner x (sc k c) = k * horner x c := by
  simp only [horner,sc,sc6,sc3,Int.cast_mul];ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem horner_mem (hl : A.valuation x < 1) (c : V) : horner x c ∈ A := by
  have hm := (A.valuation_le_one_iff x).mp hl.le
  unfold horner
  repeat' first | apply add_mem | apply mul_mem hm | exact intCast_mem A _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem horner_unpack (x : L) (p : ℕ) (hp : p < base^12) : horner x (unpack p)=pack x p := by
  have eu : ∀ n k : ℕ, p/base^n/base^k=p/base^(n+k) := by
    intro n k; rw [Nat.div_div_eq_div_mul,pow_add]
  have ef (n : ℕ) : p/base^n/base=p/base^(n+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
  have e0 : p/base^12=0 := Nat.div_eq_of_lt hp
  unfold pack
  rw [digits_step,show p/base=p/base^1 by simp]
  rw [digits_step,ef 1]
  rw [digits_step,ef 2]
  rw [digits_step,ef 3]
  rw [digits_step,ef 4]
  rw [digits_step,ef 5]
  rw [digits_step,ef 6]
  rw [digits_step,ef 7]
  rw [digits_step,ef 8]
  rw [digits_step,ef 9]
  rw [digits_step,ef 10]
  rw [digits_step,ef 11]
  rw [e0,digits_zero]
  simp only [unpack,horner,Int.cast_natCast,mul_zero,add_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem odd_val (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2)
    (q : ℕ) : A.valuation (2*(q:L)+1) = 1 := by
  have hu : A.valuation (2*(q:L)) < A.valuation 1 := by
    rw [map_mul,←hv,map_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      ((A.valuation_le_one_iff _).mpr (natCast_mem A q))) (pow_lt_one₀ zero_le hl (by decide))
  exact (A.valuation.map_add_eq_of_lt_right hu).trans (map_one _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem exact_approx [CharZero L] (hr : r^3=2) (hs : s^2=r-1) (hw : w^2=r-r^2+2*s)
    (hx : 2*x=2+r-r^2+(2+r+r^2)*s-r*s*w) (hl : A.valuation x < 1)
    (hv : A.valuation x^12=A.valuation 2) (hx0 : x≠0)
    (u z : V) (j k q p : ℕ) (d : V) (hz : ev r s w z=(2*x)^j)
    (hp : p < base^12)
    (hc : sc (2^(j+11)*(2*(q:ℤ)+1)) u =
      sc (2^k) (ml z (combo (ad (sc (2*(q:ℤ)+1) (unpack p)) (sc 16 d))))) :
    A.valuation ((ev r s w u/2^k)/x^j - pack x p) ≤ A.valuation x^48 := by
  have e := congrArg (ev r s w) hc
  simp only [sc_ev,ml_ev hr hs hw,hz,ev_combo hr hs hw hx,horner_ad,horner_sc,
    horner_unpack x p hp,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast] at e
  have e' : (2*(q:L)+1)*ev r s w u =
      2^k*x^j*((2*(q:L)+1)*pack x p+16*horner x d) := by
    apply mul_left_cancel₀ (show (2:L)^(j+11)≠0 from pow_ne_zero _ (by norm_num))
    rw [pow_add,mul_pow] at e
    rw [pow_add]
    linear_combination e
  have e'' : (2*(q:L)+1) * ((ev r s w u/2^k)/x^j - pack x p) = 16*horner x d := by
    field_simp
    linear_combination e'
  have eh := congrArg A.valuation e''
  rw [map_mul,odd_val hl hv,one_mul,show (16:L)=2^4 by ring,map_mul,map_pow,←hv,←pow_mul] at eh
  rw [eh]
  exact mul_le_of_le_one_right zero_le ((A.valuation_le_one_iff _).mpr (horner_mem hl d))

end FctCube8.K12.Coeff

end Bundled_K12Approx

/- K12ApproxRing -/
section Bundled_K12ApproxRing

namespace FctCube8.K12.Coeff
open Tower.Dy

variable {L : Type} [Field L] {A : ValuationSubring L} {x y z : L} {p q r t u v : ℕ}

abbrev Approx (A : ValuationSubring L) (x y : L) (p : ℕ) :=
  A.valuation (y-pack x p) ≤ A.valuation x^48

theorem approx_le (hl : A.valuation x < 1) (h : Approx A x y p) :
    A.valuation y ≤ 1 := by
  rw [← sub_add_cancel y (pack x p)]
  exact A.valuation.map_add_le (h.trans (pow_le_one₀ zero_le hl.le))
    ((A.valuation_le_one_iff _).mpr (pack_mem hl p))

theorem approx_mul (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2)
    (he : ep x=em x) (hy : Approx A x y p) (hz : Approx A x z q)
    (h : MulCert p q r t u v) : Approx A x (y*z) r := by
  unfold Approx
  rw [show y*z-pack x r=(y-pack x p)*z+pack x p*(z-pack x q)+(pack x p*pack x q-pack x r)
    by ring]
  refine A.valuation.map_add_le (A.valuation.map_add_le ?_ ?_) (pack_mul_congr hl hv he h)
  · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (approx_le hl hz)).trans hy
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le
      ((A.valuation_le_one_iff _).mpr (pack_mem hl p))).trans hz

theorem approx_unit (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2)
    (hy : Approx A x y p) (hp : p % base % 2=1) : A.valuation y=1 := by
  have he : (↑(p % base):L)=2*(↑(p % base/2):L)+1 := by
    have ef := congrArg (fun q : ℕ => (q:L)) (show p % base=2*(p % base/2)+1 by omega)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using ef
  have hu : A.valuation (pack x p)=1 := by
    rw [pack,digits_step,he]
    have hsmall : A.valuation (x*digits x 63 (p/base)) < A.valuation (2*↑(p % base/2)+1) := by
      rw [map_mul,odd_val hl hv]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
        ((A.valuation_le_one_iff _).mpr (digits_mem hl 63 (p/base)))) hl
    exact (A.valuation.map_add_eq_of_lt_left hsmall).trans (odd_val hl hv _)
  have hsmall : A.valuation (y-pack x p)<A.valuation (pack x p) := by
    rw [hu]
    exact lt_of_le_of_lt hy (pow_lt_one₀ zero_le hl (by decide))
  rw [←sub_add_cancel y (pack x p),A.valuation.map_add_eq_of_lt_right hsmall,hu]

theorem approx_div (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2)
    (he : ep x=em x) (hy : Approx A x y p) (hz : Approx A x z q)
    (hq : q % base % 2=1) (h : MulCert q r p t u v) : Approx A x (y/z) r := by
  have hu := approx_unit hl hv hz hq
  have hz0 : z ≠ 0 := by
    intro e; rw [e,map_zero] at hu; exact zero_ne_one hu
  have hw := approx_mul hl hv he hz (show Approx A x (pack x r) r by
    unfold Approx; rw [sub_self,map_zero];exact zero_le) h
  unfold Approx
  rw [show y/z-pack x r=(y-pack x p-(z*pack x r-pack x p))/z by field_simp;ring,
      map_div₀,hu,div_one]
  exact A.valuation.map_sub_le hy hw

theorem approx_two (A : ValuationSubring L) (x : L) : Approx A x 2 2 := by
  have h : pack x 2=2 := by
    rw [pack,digits_step,show 2/base=0 by decide,digits_zero,show 2 % base=2 by decide]
    simp
  unfold Approx; rw [h,sub_self,map_zero]; exact zero_le

theorem approx_neg_four (hv : A.valuation x^12=A.valuation 2) : Approx A x (-4) 12 := by
  have h : pack x 12=12 := by
    rw [pack,digits_step,show 12/base=0 by decide,digits_zero,show 12 % base=12 by decide]
    simp
  unfold Approx
  rw [h,show (-4:L)-12= -(2^4) by ring,A.valuation.map_neg,map_pow,←hv,←pow_mul]

theorem merge_approx (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2)
    (he : ep x=em x) {i j : ℕ}
    (hy : Approx A x (y/x^i) p) (hz : Approx A x (z/x^j) q)
    (h : MulCert p q r t u v) : Approx A x ((y*z)/x^(i+j)) r := by
  rw [pow_add,←div_mul_div_comm]
  exact approx_mul hl hv he hy hz h

theorem approx_row (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2)
    (he : ep x=em x) {a γ c : L} {n D B C : ℕ}
    (hd : Approx A x (c/x^(2*n)) D) (hb : Approx A x (a*γ) B)
    (hs : Approx A x (a*γ^2) p) (hD : D % base % 2=1)
    (hc : MulCert D C p t u v) : Row A x c a γ n D B C :=
  ⟨hd,hb,approx_div hl hv he hs hd hD hc⟩

end FctCube8.K12.Coeff

end Bundled_K12ApproxRing

/- K12BaseRows -/
section Bundled_K12BaseRows

namespace FctCube8.K12.Coeff
open Tower Tower.Dy

variable {L : Type} [Field L] [CharZero L] {A : ValuationSubring L} {r s w x : L}
variable (hr : r^3=2) (hs : s^2=r-1) (hw : w^2=r-r^2+2*s)
variable (hx : 2*x=2+r-r^2+(2+r+r^2)*s-r*s*w)
variable (hl : A.valuation x < 1) (hv : A.valuation x^12=A.valuation 2) (hx0 : x≠0)
include hr hs hw hx hl hv hx0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_2 : A.valuation ((r)/x^4 - pack x 128435922503987952796873549886345180433335535152469844277394017045177438725524252793934771037790590608605199) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,1,0),(0,0,0)),((0,0,0),(0,0,0))) p4 4 0 77231278 128435922503987952796873549886345180433335535152469844277394017045177438725524252793934771037790590608605199
    (((-14052935573,-3432527365,20162820347),(40623602792,-74742649899,18747202385)),((39636506648,-54467037771,34897205726),(-12226934534,2251466746,-349005714))) (ev_p4 hr hs hw hx) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,1,0),(0,0,0)),((0,0,0),(0,0,0)))/2^0= r := by
    simp [ev,ev6,ev3]

  rw [hu] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_4 : A.valuation (P r s - pack x 119261928035755692679583092613166362542201815302917789845995125901681856261709840619983338206024987094024197) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,0,1),(-1,0,0)),((0,0,0),(0,0,0))) p0 0 0 2806069785 119261928035755692679583092613166362542201815302917789845995125901681856261709840619983338206024987094024197
    (((-6323335593,27092177853,-19098716621),(-3408605105,-95736321640,234568885730)),((-268117929493,183763908867,-92101431233),(22694465603,-4997395339,-4198048974))) (by rw [ev_p0,pow_zero]) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,0,1),(-1,0,0)),((0,0,0),(0,0,0)))/2^0= P r s := by
    simp [ev,ev6,ev3,P]
    ring
  rw [hu] at he
  rw [pow_zero,div_one] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_8 : A.valuation (Q r s - pack x 100913939116379068730380165779635001304814007208807089247934548752971921594502923490141812273821479453327371) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,0,1),(1,0,0)),((0,0,0),(0,0,0))) p0 0 0 8418209356 100913939116379068730380165779635001304814007208807089247934548752971921594502923490141812273821479453327371
    (((-11893492769,-16432579183,-2178603379),(3529819202,-23908618593,-29241953188)),((31810968407,-43598094723,17268912734),(-16458362279,-4802522126,-11718672915))) (by rw [ev_p0,pow_zero]) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,0,1),(1,0,0)),((0,0,0),(0,0,0)))/2^0= Q r s := by
    simp [ev,ev6,ev3,Q]

  rw [hu] at he
  rw [pow_zero,div_one] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_16 : A.valuation (m r s - pack x 9173994474640221233010359303267845552083080270097357984508712998835633570491383115541229282633521060380677) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((1,-1,1),(2,1,0)),((0,0,0),(0,0,0))) p0 0 0 2806069785 9173994474640221233010359303267845552083080270097357984508712998835633570491383115541229282633521060380677
    (((-1848697589,-3280693148,5130241094),(-1421265758,-6960205852,-22897312356)),((28848851761,-31634773203,15574188694),(-10447619428,-728212653,-446634643))) (by rw [ev_p0,pow_zero]) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((1,-1,1),(2,1,0)),((0,0,0),(0,0,0)))/2^0= m r s := by
    simp [ev,ev6,ev3,m]
    ring
  rw [hu] at he
  rw [pow_zero,div_one] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_32 : A.valuation ((B r s)/x^2 - pack x 45869972326209391342963087572611860501270779179443228962510051783203871282973872086536525541351920148414473) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((-1,-1,0),(-1,-1,-1)),((0,0,0),(0,0,0))) p2 2 0 2806069785 45869972326209391342963087572611860501270779179443228962510051783203871282973872086536525541351920148414473
    (((-39740334083,221637932604,-130163072942),(-40397025021,-730172675461,1842222600967)),((-2080872211207,1474347635445,-691796716693),(197967998498,-34776358086,1088381981))) (ev_p2 hr hs hw hx) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((-1,-1,0),(-1,-1,-1)),((0,0,0),(0,0,0)))/2^0= B r s := by
    simp [ev,ev6,ev3,B]
    ring
  rw [hu] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_128 : A.valuation ((Wh r s w)/x^24 - pack x 64217961273353846762121784895274055414576194003973271172905991539035147889294598733295758924504545546469383) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,-2,2),(-4,-2,0)),((0,-2,0),(0,0,0))) p24 24 0 8418209356 64217961273353846762121784895274055414576194003973271172905991539035147889294598733295758924504545546469383
    (((-84889901925499924021389343196,521378843279354098882985170521,-307197398133251072561975698028),(-94289623139036473278700494092,-1700734798493749383849585715846,4340748276926487167159851661858)),((-4901641272134982082284269556377,3477230065172895346620276632450,-1626940386472825103559555821059),(472916333530127781421309316613,-79775795887338829398748781050,6729421788170915447781552019))) (ev_p24 hr hs hw hx) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,-2,2),(-4,-2,0)),((0,-2,0),(0,0,0)))/2^0= Wh r s w := by
    simp [ev,ev6,ev3,Wh]
    ring
  rw [hu] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_256 : A.valuation ((Wm r s w)/x^26 - pack x 82565950197002444777695976291350925661872398986324160062411922541315092504099886888099040034527768637079555) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,-4,2),(0,0,-2)),((-4,0,0),(-4,-4,-2))) p26 26 0 8418209356 82565950197002444777695976291350925661872398986324160062411922541315092504099886888099040034527768637079555
    (((-87916885037568912521805302,242294278377363488452549439541,-192739003938351876702048002144),(-153903790305530770955943346673,-555468476406600640797716097931,1887888761982216276016736422469)),((-2298496907440304817538552752575,1702404817900651102535789446034,-822724590681329805696076318399),(244597119833391918483271860720,-41910124537444868805520602679,3591861107173257956848731382))) (ev_p26 hr hs hw hx) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,-4,2),(0,0,-2)),((-4,0,0),(-4,-4,-2)))/2^0= Wm r s w := by
    simp [ev,ev6,ev3,Wm]
    ring
  rw [hu] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_512 : A.valuation ((WB r s w)/x^24 - pack x 36695977864385092329456774655802982948378882416879878855458348194175000945155884757613552028321860563238920) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((4,2,-2),(4,2,2)),((0,0,0),(0,-2,0))) p24 24 0 0 36695977864385092329456774655802982948378882416879878855458348194175000945155884757613552028321860563238920
    (((21092726655781147,501154065395406722,-425668242286559567),(-377829588883544803,-1021957170264155187,3834946916994898088)),((-4765282512640975918,3567939087076715776,-1737724756846785885),(519334339811024355,-89299867119533183,7680391953942974))) (ev_p24 hr hs hw hx) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((4,2,-2),(4,2,2)),((0,0,0),(0,-2,0)))/2^0= WB r s w := by
    simp [ev,ev6,ev3,WB]
    ring
  rw [hu] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_g7 : A.valuation (gamma7 r s w - pack x 137609916991444096242425430264945475923236173804114149391902754663051854568740392100930101595858422613409803) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,1,0),(2,1,1)),((-2,-1,0),(-2,-2,-1))) p0 0 1 8418209356 137609916991444096242425430264945475923236173804114149391902754663051854568740392100930101595858422613409803
    (((-1837693573,-87108282919,45261653070),(11297164974,218543161238,-598878078620)),((681758292363,-503465784019,220607837902),(-82364033405,-4319202912,-16756496162))) (by rw [ev_p0,pow_zero]) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,1,0),(2,1,1)),((-2,-1,0),(-2,-2,-1)))/2^1= gamma7 r s w := by
    simp [ev,ev6,ev3,gamma7,gamma7Num]
    ring
  rw [hu] at he
  rw [pow_zero,div_one] at he
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem approx_g9 : A.valuation (gamma9 r s w - pack x 18347988949280442459555516533208464755903551794187532763503847162221900888062686078221650404781145108512771) ≤ A.valuation x^48 := by
  have he := exact_approx hr hs hw hx hl hv hx0
    (((0,3,-1),(-2,-1,0)),((2,-1,-2),(0,2,0))) p0 0 1 8418209356 18347988949280442459555516533208464755903551794187532763503847162221900888062686078221650404781145108512771
    (((-4759493453,-2745108077,-34625974524),(-9558783831,-42224897351,190107355496)),((-272403233922,203424487054,-113445350332),(17986670309,-16562186646,-1560121348))) (by rw [ev_p0,pow_zero]) (by decide +kernel) (by decide +kernel)
  have hu : ev r s w (((0,3,-1),(-2,-1,0)),((2,-1,-2),(0,2,0)))/2^1= gamma9 r s w := by
    simp [ev,ev6,ev3,gamma9,gamma9Num]
    ring
  rw [hu] at he
  rw [pow_zero,div_one] at he
  exact he

end FctCube8.K12.Coeff

end Bundled_K12BaseRows
