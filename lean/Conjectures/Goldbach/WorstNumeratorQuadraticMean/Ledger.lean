import Mathlib

/-! A finite ledger. X = sqrt N, P = R V^2. Every occurrence of K below
is a finite positive real number, not an asymptotic estimate. -/

namespace Worst23.Ledger

open Real


variable {X K A B R P n L r M H G T T₀ : ℝ}

set_option maxRecDepth 4096 in
structure Broad (X K A B R P : ℝ) : Prop where
  x : 1 ≤ X
  k : 2 ≤ K
  small : K^256 ≤ X
  a : 1 ≤ A
  b : 1 ≤ B
  rows : 0 < R
  cap : R ≤ X
  rect : A*B ≤ 4*X^2
  short : A ≤ X^(4/5:ℝ)
  long : B ≤ K*A^3
  excess : K^100 * X^(23/6:ℝ) < P

set_option maxRecDepth 4096 in
theorem Broad.top (h : Broad X K A B R P) : B^2 ≤ K^4 * X^3 := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hu := Real.log_le_log (by positivity) h.rect
  have hl := Real.log_le_log hb h.long
  rw [show (4:ℝ) = 2^2 by norm_num] at hu
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch:=positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at hu hl ⊢
  linarith only [hu,hl,hk2,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/- K^8 absorbs the orbit constants and the rounding of the amplifier.
Only the height threshold, not a chosen height exponent, enters here. -/
set_option maxRecDepth 4096 in
theorem Broad.narrow (h : Broad X K A B R P)
    (horbit : P ≤ K^8 * (B^(3/2:ℝ)*X^(7/4:ℝ) + B*X^(13/6:ℝ))) :
    X^(25/18:ℝ) < B := by
  have hx := zero_lt_one.trans_le h.x
  have hb := zero_lt_one.trans_le h.b
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_nonneg (by linarith only [h.k] : 1 ≤ K)
  have hx0 := Real.log_nonneg h.x
  have hu := Real.log_le_log (by positivity) h.top
  by_contra! hsmall
  have hl := Real.log_le_log hb hsmall
  generalize h1 : B^(3/2:ℝ)*X^(7/4:ℝ) = U at horbit
  generalize h2 : B*X^(13/6:ℝ) = V at horbit
  have hh := h.excess.trans_le horbit
  rcases le_total U V with he|he
  · have hf := hh.trans_le (mul_le_mul_of_nonneg_left
      (show U+V ≤ 2*V by linarith only [he]) (by positivity))
    rw [← h2] at hf
    have ht := Real.log_lt_log (by positivity) hf
    simp (disch:=positivity) only [Real.log_mul,Real.log_rpow,Real.log_pow,Nat.cast_ofNat] at ht hu
    linarith only [ht,hu,hk0,hx0,hk2]
  · have hf := hh.trans_le (mul_le_mul_of_nonneg_left
      (show U+V ≤ 2*U by linarith only [he]) (by positivity))
    rw [← h1] at hf
    have ht := Real.log_lt_log (by positivity) hf
    simp (disch:=positivity) only [Real.log_mul,Real.log_rpow,Real.log_pow,Nat.cast_ofNat] at ht hl
    linarith only [ht,hl,hk0,hk2]

set_option maxRecDepth 4096 in
structure Pop (X K A B R P n L r M : ℝ) : Prop extends Broad X K A B R P where
  high : X^(25/18:ℝ) < B
  np : 0 < n
  lp : 0 < L
  rp : 0 < r
  mp : 0 < M
  rows_le : r ≤ R
  marks : M ≤ K*A
  occupancy : L*B ≤ K*X^2
  count : R*P ≤ K^3*B^2*n*L^2
  cells_le : n*L ≤ K^2*r*M

set_option maxRecDepth 4096 in
theorem Pop.forced (h : Pop X K A B R P n L r M) :
    K^95 * X^(23/6:ℝ) < B^2 * M * L := by
  have hx := zero_lt_one.trans_le h.x
  have hk : 0 < K := by linarith only [h.k]
  have hl := h.lp
  have hr := h.rows
  have hb := zero_lt_one.trans_le h.b
  have hm := h.mp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ K^5*R)
  calc
    _ = R*(K^100*X^(23/6:ℝ)) := by ring
    _ < R*P := mul_lt_mul_of_pos_left h.excess hr
    _ ≤ _ := h.count
    _ = K^3*B^2*L*(n*L) := by ring
    _ ≤ K^3*B^2*L*(K^2*R*M) := mul_le_mul_of_nonneg_left
      (h.cells_le.trans (by gcongr; exact h.rows_le)) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem Pop.density (h : Pop X K A B R P n L r M) : A ≤ M * X^(1/6:ℝ) := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hm := h.mp
  have hl := h.lp
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_nonneg (by linarith only [h.k] : 1 ≤ K)
  have hf := Real.log_lt_log (by positivity) h.forced
  have hr := Real.log_le_log (by positivity) h.rect
  have hu := Real.log_le_log (by positivity) h.occupancy
  rw [show (4:ℝ) = 2^2 by norm_num] at hr
  apply (Real.log_le_log_iff ha (by positivity)).mp
  simp (disch:=positivity) only [Real.log_mul,Real.log_rpow,Real.log_pow,Nat.cast_ofNat] at hf hr hu ⊢
  linarith only [hf,hr,hu,hk2,hk0]

set_option maxRecDepth 4096 in
theorem Pop.amplified (h : Pop X K A B R P n L r M) (hh : 0 < H)
    (hh' : H*M ≤ K^5*A) : n*H^2 ≤ X^(7/6:ℝ) := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hm := h.mp
  have hn := h.np
  have hl := h.lp
  have hR := h.rows
  have hr := h.rp
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_nonneg (by linarith only [h.k] : 1 ≤ K)
  have hf := Real.log_lt_log (by positivity) h.forced
  have hrec := Real.log_le_log (by positivity) h.rect
  have hu := Real.log_le_log (by positivity) h.cells_le
  have hl' := Real.log_le_log (by positivity) hh'
  have hq := Real.log_le_log hr (h.rows_le.trans h.cap)
  rw [show (4:ℝ) = 2^2 by norm_num] at hrec
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch:=positivity) only [Real.log_mul,Real.log_rpow,Real.log_pow,Nat.cast_ofNat] at hf hrec hu hl' ⊢
  linarith only [hf,hrec,hu,hl',hq,hk2,hk0]


set_option maxRecDepth 4096 in
structure Tally (X K A B R P n L r M H G T T₀ : ℝ) : Prop extends Pop X K A B R P n L r M where
  amp : 0 < H
  amp_le : H*M ≤ K^5*A
  gcd : 1 ≤ G
  raw : 0 < T₀
  output : 0 < T
  lower : r*M*G*(H*M)^2 ≤ K^7*A*T₀

noncomputable def allowance (X K A B G T₀ : ℝ) : ℝ :=
  K^30*T₀*G*X^(7/2:ℝ)/(A*B^2)

set_option maxRecDepth 4096 in
theorem Tally.repeats (h : Tally X K A B R P n L r M H G T T₀) :
    K^5*T₀*G*X^2/(A*B) + K^16*r*H^2*X^(1/6:ℝ)*((X*A/B)^3 + (X*A/B)^2) ≤
      3 * allowance X K A B G T₀ := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hm := h.mp
  have hr := h.rp
  have ht := h.raw
  have hh := h.amp
  have hg := zero_lt_one.trans_le h.gcd
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_nonneg (by linarith only [h.k] : 1 ≤ K)
  have hg0 := Real.log_nonneg h.gcd
  have hx0 := Real.log_nonneg h.x
  have hd := Real.log_le_log ha h.density
  have hw := Real.log_le_log (by positivity) h.top
  have hl := Real.log_le_log (by positivity) h.lower
  have hn := Real.log_lt_log (by positivity) h.high
  have hu := Real.log_le_log (by positivity) h.rect
  rw [show (4:ℝ) = 2^2 by norm_num] at hu
  simp (disch:=positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
    at hd hw hl hn hu
  rw [mul_add,← add_assoc,show (3:ℝ) = 1+1+1 by norm_num,add_mul,add_mul,one_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;> unfold allowance <;>
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_div,Real.log_rpow,Nat.cast_ofNat]
  · linarith only [hw,hk0]
  · linarith only [hd,hl,hn,hu,hk0,hk2,hg0]
  · linarith only [hd,hl,hn,hu,hk0,hk2,hg0,hx0]

/- Cauchy on the record fibres, allowing both kinds of repeat to
contribute simultaneously. -/
set_option maxRecDepth 4096 in
theorem Tally.forget (h : Tally X K A B R P n L r M H G T T₀)
    (hc : T₀^2 ≤ T * (K^5*T₀*G*X^2/(A*B) +
      K^16*r*H^2*X^(1/6:ℝ)*((X*A/B)^3 + (X*A/B)^2))) :
    T₀*A*B^2 ≤ K^32*T*G*X^(7/2:ℝ) := by
  have ht := h.output
  have ht' := h.raw
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hx := zero_lt_one.trans_le h.x
  have hg := zero_lt_one.trans_le h.gcd
  have hk : 0 < K := by linarith only [h.k]
  have he := hc.trans (mul_le_mul_of_nonneg_left h.repeats ht.le)
  unfold allowance at he
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_left _ ht'
  calc
    _ = T₀^2*(A*B^2) := by ring
    _ ≤ _ := he
    _ = 3 * (T₀*(K^30*T*G*X^(7/2:ℝ))) := by ring
    _ ≤ K^2 * (T₀*(K^30*T*G*X^(7/2:ℝ))) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [h.k]) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem Tally.reject (h : Tally X K A B R P n L r M H G T T₀)
    (hc : T₀^2 ≤ T * (K^5*T₀*G*X^2/(A*B) +
      K^16*r*H^2*X^(1/6:ℝ)*((X*A/B)^3 + (X*A/B)^2)))
    (hs : L*T ≤ K^22*H^2*n*(X^(7/6:ℝ) + R*A*H^2*n/B)) : False := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hm := h.mp
  have hn := h.np
  have hl := h.lp
  have hR := h.rows
  have hr := h.rp
  have ht := h.raw
  have ht' := h.output
  have hh := h.amp
  have hg := zero_lt_one.trans_le h.gcd
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_pos (by linarith only [h.k] : 1 < K)
  have h1 := Real.log_lt_log (by positivity) h.forced
  have h2 := Real.log_le_log (by positivity) h.cells_le
  have h3 := Real.log_le_log (by positivity) h.lower
  have h4 := Real.log_le_log (by positivity) (h.forget hc)
  have h5 := Real.log_le_log (by positivity) h.top
  have h6 := Real.log_le_log (by positivity) h.rect
  have h7 := Real.log_le_log (by positivity) (h.amplified hh h.amp_le)
  have h8 := Real.log_le_log hR h.cap
  rw [show (4:ℝ) = 2^2 by norm_num] at h6
  simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_rpow,Nat.cast_ofNat]
    at h1 h2 h3 h4 h5 h6 h7
  rcases le_total (R*A*H^2*n/B) (X^(7/6:ℝ)) with he|he
  · have hz := Real.log_le_log (by positivity) (hs.trans (mul_le_mul_of_nonneg_left
      (show X^(7/6:ℝ) + R*A*H^2*n/B ≤ 2*X^(7/6:ℝ) by linarith only [he]) (by positivity)))
    simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_rpow,Nat.cast_ofNat] at hz
    linarith only [hz,h1,h2,h3,h4,h5,hk2,hk0]
  · have hz := Real.log_le_log (by positivity) (hs.trans (mul_le_mul_of_nonneg_left
      (show X^(7/6:ℝ) + R*A*H^2*n/B ≤ 2*(R*A*H^2*n/B) by linarith only [he]) (by positivity)))
    simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_div,Nat.cast_ofNat] at hz
    linarith only [hz,h1,h2,h3,h4,h6,h7,h8,hk2,hk0]


set_option maxRecDepth 4096 in
theorem Broad.amplifier (h : Broad X K A B R P) :
    ∃ Z : ℕ, 0 < Z ∧ K^2 * B * (A*Z)^2 ≤ X^(17/6:ℝ) ∧
      X^(17/12:ℝ) ≤ 2 * K^2 * (A*Z) * Real.sqrt B := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_nonneg (by linarith only [h.k] : 1 ≤ K)
  let z := X^(17/12:ℝ) / (K^2*A*Real.sqrt B)
  have h2 : 2 ≤ z := by
    unfold z
    rw [le_div_iff₀ (by positivity)]
    have h1 := Real.log_le_log (by positivity) h.small
    have h2 := Real.log_le_log (by positivity) h.short
    have h3 := Real.log_le_log (by positivity) h.rect
    rw [show (4:ℝ) = 2^2 by norm_num] at h3
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_sqrt,Real.log_rpow,
      Nat.cast_ofNat] at h1 h2 h3 ⊢
    linarith only [h1,h2,h3,hk2,hk0]
  have hp : 0 < z := by linarith only [h2]
  let Z := ⌊z⌋₊
  have hf : (Z:ℝ) ≤ z := Nat.floor_le hp.le
  have hl : z ≤ 2*(Z:ℝ) := by
    have hh : z < (Z:ℝ) + 1 := Nat.lt_floor_add_one z
    linarith only [hh,h2]
  have hz : 0 < (Z:ℝ) := by linarith only [hp,hl]
  have hroot : 0 < Real.sqrt B := Real.sqrt_pos.mpr hb
  unfold z at hf hl
  rw [le_div_iff₀ (by positivity)] at hf
  rw [div_le_iff₀ (by positivity)] at hl
  refine ⟨Z,Nat.cast_pos.mp hz,?_,hl.trans_eq (by ring)⟩
  have hz' := pow_le_pow_left₀ (by positivity) hf 2
  rw [← Real.rpow_mul_natCast hx.le,show (17/12:ℝ)*↑(2:ℕ)=17/6 by norm_num] at hz'
  apply le_trans _ hz'
  rw [mul_pow (Z:ℝ), mul_pow _ (Real.sqrt B), Real.sq_sqrt hb.le]
  have hle : K^2 ≤ (K^2)^2 := le_self_pow₀ (one_le_pow₀ (by linarith only [h.k] : 1 ≤ K)) (by decide)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hb.le)
    (sq_nonneg (A*Z))).trans_eq (by ring)

set_option maxRecDepth 4096 in
theorem Broad.price (h : Broad X K A B R P) {Z : ℝ} (hz : 0 < Z)
    (hlo : X^(17/12:ℝ) ≤ 2*K^2*(A*Z)*Real.sqrt B)
    (hu : P ≤ K^3 * B * (A*Z)^2 * X^(1/6:ℝ) * ((X/(A*Z))^3 + 2*(X/(A*Z))^2)) :
    X^(25/18:ℝ) < B := by
  have hx := zero_lt_one.trans_le h.x
  have ha := zero_lt_one.trans_le h.a
  have hb := zero_lt_one.trans_le h.b
  have hk : 0 < K := by linarith only [h.k]
  have hk2 := Real.log_le_log (by norm_num) h.k
  have hk0 := Real.log_nonneg (by linarith only [h.k] : 1 ≤ K)
  have hh := Real.log_le_log (by positivity) hlo
  simp (disch:=positivity) only [Real.log_mul, Real.log_pow, Real.log_sqrt, Real.log_rpow,
    Nat.cast_ofNat] at hh
  apply h.narrow
  apply hu.trans
  rw [mul_add, mul_add (K^8)]
  apply add_le_add <;> apply (Real.log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch:=positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_rpow,Nat.cast_ofNat] <;>
    linarith only [hh,hk2,hk0]


end Worst23.Ledger
