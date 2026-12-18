import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Basic
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Dual
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.MiddleBound
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.HeightCore

namespace Ref939.Low.High

theorem keep_of_squarefree {n : Nat} (h : Squarefree n) : kept64 n := by
  have avoid (d : Nat) (hd : 1 < d) : avoids n d := by
    simp only [avoids, Bool.not_eq_true', Bool.eq_false_iff]
    intro he
    rw [Nat.beq_eq] at he
    exact (Nat.ne_of_gt hd) (Nat.isUnit_iff.mp (h d (Nat.dvd_of_mod_eq_zero he)))
  simp only [kept64, kept, Bool.and_eq_true]
  repeat' first | constructor | apply avoid _ (by decide)

theorem scan_ok {B k a b lo u : Nat} {f : Nat → Bool}
    (ok : scan B k a f b lo) (low : lo ≤ u) (high : u < lo+2^b)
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
      (scan B k a f b lo && scan B k a f b (lo+(1 <<< b)))) = true at ok
    simp only [Nat.ble_eq, Bool.or_eq_true, n, false_or, Bool.and_eq_true,
      Nat.shiftLeft_eq, one_mul] at ok
    rw [pow_succ] at high
    rcases lt_or_ge u (lo+2^b) with h|h
    · exact ih ok.1 low h
    · exact ih ok.2 h (by omega)

theorem cover_fine {t : Table} (ht : t.base = 2^64) (ok : Z t 10 1)
    {n : Nat} (f : Form n) (small : n < t.base) (keepn : keep f.u f.v f.w f.z n) :
    fine t n := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,sq,rfl⟩ := f
  change keep u v w z (z^7*w^6*v^5*u^4) = true at keepn
  have h₅ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hu 4)) small
  have h₆ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hv 5)) h₅
  have h₇ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hw 6)) h₆
  have h₇' : 1*z^7 < t.base := by rwa [one_mul]
  have a := scan_ok ok hz (reach (bits:=64) (by decide) (by decide) (ht ▸ h₇')) h₇'
  have b := scan_ok a hw (reach (bits:=64) (by positivity) (by decide) (ht ▸ h₆)) h₆
  have c := scan_ok b hv (reach (bits:=64) (by positivity) (by decide) (ht ▸ h₅)) h₅
  change U t z w v 16 1 = true at c
  simp only [U, keep_of_squarefree sq, Bool.not_true,Bool.false_or] at c
  have last : u < 1+2^16 :=
    reach (bits:=64) (a:=z^7*w^6*v^5) (u:=u) (k:=4) (by positivity) (by decide) (ht ▸ small)
  have ans := scan_ok (a:=z^7*w^6*v^5) (u:=u) (k:=4)
    (f:=fun i => !keep i v w z (z^7*w^6*v^5*i^4) || fine t (z^7*w^6*v^5*i^4))
    c hu last small
  simpa only [keepn,Bool.not_true,Bool.false_or] using ans

private theorem raw_signed {B n : Nat} (h : n < B) : raw B (signed B n) = n := by
  unfold signed raw
  split <;> omega

private theorem impossible {t : Table} (ht : t.valid) {x y e : Nat}
    (hx : x < t.base) (hy : y < t.base)
    (ax : fine t x) (ay : fine t y) (ae : fine t e)
    (ox : x % 2=1) (oy : y % 2=1) (ee : 16∣e)
    (cp : x.Coprime y) (eq : x+y=e ∨ x+e=y) : False := by
  simp only [fine,ox,oy,show e % 2=0 by omega] at ax ay ae
  have cx : Nat.gcd e (raw t.base (signed t.base x)) = 1 := by
    rw [raw_signed hx]
    rcases eq with eq|eq
    · rw [← eq]
      exact (Nat.coprime_self_add_right.mpr cp).symm.gcd_eq_one
    · rw [← eq] at cp
      exact (Nat.coprime_self_add_right.mp cp).symm.gcd_eq_one
  have cy : Nat.gcd e (raw t.base (signed t.base y)) = 1 := by
    rw [raw_signed hy]
    rcases eq with eq|eq
    · rw [← eq]
      exact (Nat.coprime_add_self_left.mpr cp).gcd_eq_one
    · rw [← eq] at cp ⊢
      exact (Nat.coprime_add_self_right.mpr (Nat.coprime_self_add_right.mp cp).symm).gcd_eq_one
  have a := Table.safe_pick (slot:=guess) ht ax ay ae cx
  have b := Table.safe_pick (slot:=guess) ht ay ax ae cy
  unfold signed at a b
  split at a <;> split at a <;> split_ifs at b <;> omega

theorem forbid {t : Table} (ht : t.valid) {a b c : Nat} (s : Sum a b c)
    (hc : c < t.base) (fa : fine t a) (fb : fine t b) (fc : fine t c) : False := by
  have eq := s.eq
  have cop := s.cop
  have nod : ¬(2 ∣ a ∧ 2 ∣ b) :=
    fun ⟨i,j⟩ => by have hd := Nat.dvd_gcd i j; rw [cop.gcd_eq_one] at hd; omega
  by_cases ea : 2 ∣ a
  · refine impossible ht (by omega) hc fb fc fa (by omega) (by omega)
      (s.fa.2 2 Nat.prime_two ea) ?_ (Or.inr (by omega))
    rw [← eq]
    exact Nat.coprime_add_self_right.mpr cop.symm
  by_cases eb : 2 ∣ b
  · refine impossible ht (by omega) hc fa fc fb (by omega) (by omega)
      (s.fb.2 2 Nat.prime_two eb) ?_ (Or.inr eq)
    rw [← eq]
    exact Nat.coprime_self_add_right.mpr cop
  exact impossible ht (by omega) (by omega) fa fb fc (by omega) (by omega)
    (s.fc.2 2 Nat.prime_two (by omega)) cop (Or.inl eq)

end Ref939.Low.High

namespace Ref939.Role
open Low

theorem cover {t : Dual} (ok : Z t 10 1) {n : Nat} (f : Form n) (small : n < 2^64) :
    check t f.u f.v f.w f.z n := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,sq,rfl⟩ := f
  have h₅ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hu 4)) small
  have h₆ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hv 5)) h₅
  have h₇ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hw 6)) h₆
  have h₇' : 1*z^7 < 2^64 := by rwa [one_mul]
  have a := High.scan_ok ok hz (reach (bits:=64) (by decide) (by decide) h₇') h₇'
  have b := High.scan_ok a hw (reach (bits:=64) (by positivity) (by decide) h₆) h₆
  have c := High.scan_ok b hv (reach (bits:=64) (by positivity) (by decide) h₅) h₅
  change U t z w v 16 1 = true at c
  simp only [U,High.keep_of_squarefree sq,Bool.not_true,Bool.false_or] at c
  have last : u < 1+2^16 :=
    reach (bits:=64) (a:=z^7*w^6*v^5) (u:=u) (k:=4) (by positivity) (by decide) small
  exact High.scan_ok (a:=z^7*w^6*v^5) (u:=u) (k:=4)
    (f:=fun i => check t i v w z (z^7*w^6*v^5*i^4)) c hu last small

end Ref939.Role

namespace Ref939.Role
open P939.Tame

variable {x e c n : ℕ}

def cost (f : Form n) : ℕ :=
  2^(7*58+penaltyBits n+extraBits f.v f.w f.z) * regionKey f.v f.w f.z

theorem scale (f : Form n) : Middle.cost f = 2^42 * cost f := by
  unfold Middle.cost cost
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  congr 2 <;> omega

set_option maxRecDepth 8192 in
theorem ratio (s : Sum x e c) (X : Form x) (E : Form e) (C : Form c)
    (lo : 2^58 ≤ c) (hx : x % 2 = 1) (he : 16 ∣ e) : c < 8*x ∧ c < 256*e := by
  have eq := s.eq
  constructor
  · by_contra! h
    have easy := Middle.even_lb E he
    rw [scale] at easy
    have minE : 2^525 ≤ cost E :=
      Nat.le_of_mul_le_mul_left (show 2^42*2^525 ≤ 2^42*cost E from
        (show 2^42*2^525 ≤ 2^(7*64+119) by decide +kernel).trans easy) (by decide)
    have up : cost E * 7^83 * 128^151 < 2^440*8^83*174^151 :=
      weighted_part (R:=8) (m:=7) (p:=128) (a:=46) s.swap.primitive s.swap.eq
        s.fa.beal s.fc.beal E.eq E.hu E.hv E.hw E.hz lo (by decide) (by decide)
        (by decide) (by decide) (by omega) (by decide)
    have b := Nat.mul_le_mul_right (128^151) (Nat.mul_le_mul_right (7^83) minE)
    exact (show 2^440*8^83*174^151 ≤ 2^525*7^83*128^151 by decide +kernel).not_gt
      (b.trans_lt up)
  · by_contra! h
    have h₁ : 255*c ≤ 256*x := by omega
    have large {m : ℕ} (f : Form m) (big : 9 ≤ f.v*f.w*f.z) :
        2^406*9^16 ≤ cost f := by
      have up := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)).trans
        (Middle.support_lb f (Nat.zero_le _))
      rw [scale] at up
      exact Nat.le_of_mul_le_mul_left
        ((show 2^42*(2^406*9^16) ≤ 2^(7*64+0)*9^16 by decide +kernel).trans up)
        (by decide)
    have xlt : X.v*X.w*X.z < 9 := by
      by_contra! big
      have up : cost X * 255^83 * 16^151 < 2^440*256^83*17^151 :=
        weighted_part (R:=256) (m:=255) (p:=16) (a:=1) s.primitive s.eq
          s.fb.beal s.fc.beal X.eq X.hu X.hv X.hw X.hz lo (by decide) (by decide)
          (by decide) (by decide) h₁ (by decide)
      have b := Nat.mul_le_mul_right (16^151) (Nat.mul_le_mul_right (255^83) (large X big))
      exact (show 2^440*256^83*17^151 ≤ 2^406*9^16*255^83*16^151 by decide +kernel).not_gt
        (b.trans_lt up)
    have clt : C.v*C.w*C.z < 9 := by
      by_contra! big
      have up : cost C * 16^151 < 2^440*17^151 :=
        weighted_total (R:=256) (m:=255) (n:=0) (p:=16) (a:=16) (b:=1)
          s.primitive.cab s.eq s.fa.beal s.fb.beal C.eq C.hu C.hv C.hw C.hz lo
          (by decide) (by decide) (by decide) h₁ (by simp) (by decide) (by decide)
      have b := Nat.mul_le_mul_right (16^151) (large C big)
      exact (show 2^440*17^151 ≤ 2^406*9^16*16^151 by decide +kernel).not_gt (b.trans_lt up)
    obtain ⟨xx,cc⟩ := Middle.small_pair s X C hx he xlt clt
    exact s.notSqFirst (C.isSq.mpr cc) (X.isSq.mpr xx)

end Ref939.Role

namespace Ref939.Role
open Low Low.High Real

variable {a b x e c n : ℕ}

private theorem penalty_eq (n : ℕ) : penalty n = P939.Repeated.penaltyBits n := by
  simp only [penalty,P939.Repeated.penaltyBits,Nat.dvd_iff_mod_eq_zero]

private theorem j_ok (u : ℕ) : J u ^ 2 ∣ u ∧ ¬ 2 ∣ J u := by
  unfold J
  split_ifs <;> norm_num <;> omega

private theorem odd_ok (q : ℕ) : oddPart q ∣ q ∧ ¬ 2 ∣ oddPart q := by
  unfold oddPart
  split_ifs
  · exact ⟨dvd_refl _,by omega⟩
  · exact ⟨⟨2, by omega⟩,by omega⟩
  · exact ⟨one_dvd _,by decide⟩

private theorem extras (u v w z : ℕ) :
    (J u)^2*K u v w z ∣ u ∧ K u v w z ∣ v*w*z ∧ ¬2 ∣ J u*K u v w z := by
  let d := u/(J u)^2
  have h := j_ok u
  have k := odd_ok (d.gcd (v*w*z))
  refine ⟨?_,dvd_trans k.1 (Nat.gcd_dvd_right _ _),?_⟩
  · have div : K u v w z ∣ d := dvd_trans k.1 (Nat.gcd_dvd_left _ _)
    have eq : (J u)^2 * d = u := Nat.mul_div_cancel' h.1
    exact dvd_trans (mul_dvd_mul (dvd_refl _) div) (dvd_of_eq eq)
  · exact fun hd => (Nat.prime_two.dvd_mul.mp hd).elim h.2 k.2

private theorem arch (s : Sum a b c) (hc : 2^57 ≤ c) :
    max 9 (log (√(a:ℝ) + √(b:ℝ))) ≤ log c / 2 + log 2 / 2 := by
  have ha := s.fa.1
  have hb := s.fb.1
  have cp := s.fc.1
  have hp : 57*log 2 ≤ log c := by
    have r := log_le_log (by positivity : 0 < (2:ℝ)^57) (by exact_mod_cast hc : (2:ℝ)^57 ≤ c)
    simpa only [log_pow,Nat.cast_ofNat] using r
  refine max_le (by linarith only [hp,log_two_gt_d9]) ?_
  have eq : (a:ℝ)+b = c := by exact_mod_cast s.eq
  have hs : √(a:ℝ) + √(b:ℝ) ≤ √(2*c:ℝ) := by
    apply le_sqrt_of_sq_le
    nlinarith only [sq_nonneg (√(a:ℝ)-√(b:ℝ)),sq_sqrt (Nat.cast_nonneg a),
      sq_sqrt (Nat.cast_nonneg b),eq]
  have p := log_le_log (by positivity) hs
  rw [log_sqrt (by positivity),log_mul (by positivity) (by positivity)] at p
  linarith only [p]

private theorem overall (s : Sum a b c) (f : Form c) (hc : 2^57 ≤ c) :
    2^penalty c * High.key f.u f.v f.w f.z * c^7 < 2^523 := by
  let j := J f.u
  let k := K f.u f.v f.w f.z
  obtain ⟨hj,hk,ho⟩ := extras f.u f.v f.w f.z
  have jp : 0 < j := Nat.pos_of_ne_zero (fun e => ho (by change J f.u = 0 at e; simp [e]))
  have kp : 0 < k := Nat.pos_of_ne_zero (fun e =>
    ho (by change K f.u f.v f.w f.z = 0 at e; simp [e]))
  have hv := f.hv
  have hw := f.hw
  have hz := f.hz
  have cp := s.fc.1
  have wt := P939.Repeated.weighted (J:=j) (K:=k) s.primitive.cab s.fa.beal
    s.fb.beal f.eq f.hu hv hw hz hj hk ho
  have cap := arch s hc
  rw [penalty_eq]
  by_contra! e
  have bad := log_le_log (by positivity : 0 < (2:ℝ)^523)
    (by exact_mod_cast e : (2:ℝ)^523 ≤ (2:ℝ)^P939.Repeated.penaltyBits c *
      ((f.v:ℝ)^16*(f.w:ℝ)^29*(f.z:ℝ)^41*(j:ℝ)^53*(k:ℝ)^42)*(c:ℝ)^7)
  repeat rw [log_mul (by positivity) (by positivity)] at bad
  simp only [log_pow,Nat.cast_ofNat] at bad
  linarith only [wt,cap,bad,log_two_gt_d9,log_natCast_nonneg c,log_natCast_nonneg f.v,
    log_natCast_nonneg f.w,log_natCast_nonneg f.z]

private theorem total (s : Sum a b c) (f : Form c) (hc : 2^58 ≤ c) :
    2^(extra f.v f.w f.z) * key f.v f.w f.z * c^7 < 2^523 := by
  have hv := f.hv
  have hw := f.hw
  have hz := f.hz
  have cp := s.fc.1
  have wt := P939.Tame.total_limit s.primitive.cab s.eq s.fa.beal s.fb.beal f.eq f.hu hv hw hz
    (by omega)
  by_contra! e
  have bad := log_le_log (by positivity : 0 < (2:ℝ)^523)
    (by exact_mod_cast e : (2:ℝ)^523 ≤ (2:ℝ)^P939.Tame.extraBits f.v f.w f.z *
      ((f.v:ℝ)^16*(f.w:ℝ)^29*(f.z:ℝ)^41)*(c:ℝ)^7)
  repeat rw [log_mul (by positivity) (by positivity)] at bad
  simp only [log_pow,Nat.cast_ofNat] at bad
  have nonneg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (P939.Tame.penaltyBits c))
    (show 0 ≤ log 2 by linarith only [log_two_gt_d9])
  linarith only [wt,bad,nonneg,log_two_gt_d9,log_natCast_nonneg c,log_natCast_nonneg f.v,
    log_natCast_nonneg f.w,log_natCast_nonneg f.z]

theorem top (s : Sum x e c) (f : Form c) (hc : 2^58 ≤ c) : height f.u f.v f.w f.z c := by
  simp only [height,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
  have o := overall s f (by omega)
  have h := Nat.le_mul_of_pos_left (High.key f.u f.v f.w f.z) (show 0 < 2^penalty c by positivity)
  exact ⟨⟨hc,(Nat.mul_le_mul_right (c^7) h).trans_lt o⟩,total s f hc⟩

theorem gate (s : Sum a b c) (f : Form a) (lo : 2^58 ≤ c) (hi : c < 2^64)
    {k : ℕ} (hk : k < 256) (h : k*c ≤ 256*a) : guard f.u f.v f.w f.z a k := by
  have eq := s.eq
  let m := a >>> 56
  have mr : m*2^64 ≤ 256*a := by
    unfold m
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hm : m < 256 := by omega
  have hr : max m k * c ≤ 256*a := by
    rcases le_total m k with l|l
    · rw [max_eq_right l]
      exact h
    · rw [max_eq_left l]
      exact (Nat.mul_le_mul_left m hi.le).trans mr
  obtain ⟨hj,hd,ho⟩ := extras f.u f.v f.w f.z
  unfold guard upper lower
  simp only [Bool.and_eq_true,Nat.blt_eq,penalty_eq]
  constructor
  · exact P939.Repeated.upper_part (m:=m) (R:=256) (p:=1024) (a:=ceil m) s.primitive s.eq
      s.fb.beal s.fc.beal f.eq f.hu f.hv f.hw f.hz hj hd ho hi
      (by decide) (by decide) (by decide) mr (ceil_ok ⟨m,hm⟩)
  · have hmk : max m k < 256 := by omega
    exact P939.Tame.weighted_part (m:=max m k) (R:=256) (p:=1024) (a:=ceil (max m k))
      s.primitive s.eq s.fb.beal s.fc.beal f.eq f.hu f.hv f.hw f.hz lo
      (by decide) (by decide) (by decide) hmk.le hr (ceil_ok ⟨_,hmk⟩)

theorem bounds (s : Sum x e c) (X : Form x) (E : Form e) (C : Form c)
    (lo : 2^58 ≤ c) (hi : c < 2^64) (hx : x % 2=1) (he : 16 ∣ e) :
    odd X.u X.v X.w X.z x ∧ even E.u E.v E.w E.z e ∧ height C.u C.v C.w C.z c := by
  have eq := s.eq
  obtain ⟨rx,re⟩ := ratio s X E C lo hx he
  simp only [odd,even,Bool.and_eq_true,Nat.ble_eq]
  exact ⟨⟨by omega,gate s X lo hi (by decide) (by omega)⟩,
    ⟨⟨by omega,by omega⟩,gate s.swap E lo hi (by decide) (by omega)⟩,top s C lo⟩

end Ref939.Role

namespace Ref939.Role
open Low

variable {a b x e c n : ℕ}

theorem square_mod (h : IsSquare c) (hc : c % 2=1) : c % 8=1 := by
  obtain ⟨k,rfl⟩ := h
  have all : ∀ i : Fin 8, (i.val*i.val) % 8 = 0 ∨ (i.val*i.val) % 8=1 ∨
      (i.val*i.val) % 8=4 := by decide +kernel
  have h' := all ⟨k % 8,by omega⟩
  change (k % 8*(k % 8)) % 8=0 ∨ (k % 8*(k % 8)) % 8=1 ∨ (k % 8*(k % 8)) % 8=4 at h'
  simp only [← Nat.mul_mod] at h'
  omega

set_option maxRecDepth 8192 in
theorem reject (s : Sum x e c) (hx : x % 2=1) (he : 16 ∣ e)
    (X : Form x) (C : Form c) (hi : c < 2^64)
    {t : Dual} (valid : t.valid) (base : t.table.base = 2^64)
    (ax : first t X.v X.z x) (ae : t.clear e) (ac : last t C.v C.z c) : False := by
  have eq := s.eq
  have hc : c % 2=1 := by omega
  have md : x % 8=c % 8 := by omega
  simp only [last,Bool.and_eq_true,Bool.or_eq_true] at ac
  unfold first at ax
  by_cases h : special X.v X.z x = true
  · rw [h,Bool.cond_true] at ax
    have hm : (c % 8).beq 1 = true := by
      simp only [special,Bool.and_eq_true,Nat.beq_eq] at h
      exact Nat.beq_eq.mpr (md.symm.trans h.1)
    have v := ac.2
    rw [hm,Bool.not_true] at v
    have right : t.side false (2^64+c) := v.resolve_left (by decide)
    have cop : Nat.gcd e (raw t.table.base (2^64+x)) = 1 := by
      rw [base,show raw (2^64) (2^64+x) = x by unfold raw; omega]
      exact s.cop.symm.gcd_eq_one
    exact t.safe valid ax right ae cop (by omega)
  · rw [Bool.eq_false_iff.mpr h,Bool.cond_false] at ax
    have big : 1 < C.v*C.z := by
      by_contra! small
      have sq := C.isSq.mpr small
      have ms := square_mod sq hc
      have lx := mt X.isSq.mpr (s.notSqFirst sq)
      exact h (by simp only [special,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq]; omega)
    have v := ac.1
    rw [Nat.blt_eq.mpr big,Bool.not_true] at v
    have left : t.side true (2^64-c) := v.resolve_left (by decide)
    have cop : Nat.gcd e (raw t.table.base (2^64-c)) = 1 := by
      rw [base,show raw (2^64) (2^64-c) = c by unfold raw; omega]
      rw [← eq]
      exact (Nat.coprime_add_self_right.mpr s.cop.symm).gcd_eq_one
    exact t.safe valid left ax ae cop (by omega)

set_option maxRecDepth 8192 in
theorem exclude {t : Dual} (valid : t.valid) (base : t.table.base = 2^64)
    (ok : Z t 10 1) (s : Sum a b c) (lo : 2^58 ≤ c) (hi : c < 2^64) : False := by
  have hc := s.odd_top (by omega)
  have choice : ∃ x e, Sum x e c ∧ x % 2=1 ∧ 16 ∣ e := by
    have := s.eq
    by_cases he : 2 ∣ b
    · exact ⟨a,b,s,by omega,s.fb.2 2 Nat.prime_two he⟩
    · exact ⟨b,a,s.swap,by omega,s.fa.2 2 Nat.prime_two (by omega)⟩
  obtain ⟨x,e,p,hx,he⟩ := choice
  obtain ⟨X⟩ := p.fa.canonical
  obtain ⟨E⟩ := p.fb.canonical
  obtain ⟨C⟩ := p.fc.canonical
  obtain ⟨kx,ke,kc⟩ := bounds p X E C lo hi hx he
  have eq := p.eq
  have ax := cover ok X (by omega)
  have ae := cover ok E (by omega)
  have ac := cover ok C hi
  simp only [check, hx,show (1:ℕ).beq 0 = false by rfl,Bool.cond_false,kx,
    Bool.not_true,Bool.false_or,Bool.and_eq_true] at ax
  simp only [check, hc,show (1:ℕ).beq 0 = false by rfl,Bool.cond_false,kc,
    Bool.not_true,Bool.false_or,Bool.and_eq_true] at ac
  simp only [check,show e % 2=0 by omega,show (0:ℕ).beq 0 = true by rfl,Bool.cond_true,ke,
    Bool.not_true,Bool.false_or] at ae
  exact reject p hx he X C hi valid base ax.1 ae ac.2

end Ref939.Role
