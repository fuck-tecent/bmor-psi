import Conjectures.Goldbach.PcDigitDiffProjection.Strong

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape
variable {P Q : Tape} {n m d e x y r c : ℕ} {f : Bool}

def coefD (a : ℕ) := if a=1 then 8*money 4 else if a=2 then 100 else 1

def coefN (a k : ℕ) :=
  if a=1 then freeUnits k else if a=2 then (if 49≤57-k then 97 else 0) else 1

def coefA (a k : ℕ) : ℝ :=
  if a=1 then slack k else if a=2 then lead (57-k) else 1

theorem coef_eq (a k : ℕ) :
    coefA a k = (coefN a k:ℝ)/coefD a := by
  simp only [coefA,coefN,coefD,slack,lead]
  split_ifs <;> push_cast <;> norm_num

theorem coef_nn (a k : ℕ) : 0 ≤ coefA a k := by
  rw [coef_eq]
  positivity

def ampl (f : Bool) (i : ℕ) := if f then i-19 else 1

def approved (x y n m d e r a g : ℕ) (f : Bool) (cond : ℕ → ℕ → Bool) :=
  every (fun i =>
    every (fun j => !(cond i j) ||
      decide ((1000*ampl f i)^2*(part 192 i x * part 192 j y)*(coefD a*coefD g) ≤
        r^2*(coefN a i * coefN g j)*(money d*money e))) (m+1)) (n+1)

theorem coef_pos (a : ℕ) : 0 < (coefD a:ℝ) := by
  unfold coefD
  have := money_pos 4
  split_ifs <;> push_cast <;> positivity

theorem certified {a g : ℕ} {cond : ℕ → ℕ → Bool}
    (hp : Codes P d x) (hq : Codes Q e y) (hl : d≤4) (hk : e≤4)
    (hh : approved x y P.len Q.len d e r a g f cond = true)
    {i j : ℕ} (hi : i ∈ P.S) (hj : j ∈ Q.S) (hc : cond i j = true) :
    (ampl f i:ℝ)^2*(P.w i*Q.w j) ≤ ((r:ℝ)/1000)^2*(coefA a i*coefA g j) := by
  have ht := every_get (every_get hh i (mem_range.mp hi)) j (mem_range.mp hj)
  simp only [hc,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ht
  have he : (1000*(ampl f i:ℝ))^2*((part 192 i x:ℝ) * part 192 j y)*(coefD a*coefD g) ≤
        (r:ℝ)^2*(coefN a i * (coefN g j:ℝ))*(money d*money e) := by exact_mod_cast ht
  rw [hp.weight_eq hl hi,hq.weight_eq hk hj,coef_eq,coef_eq]
  have h₁ := money_pos d
  have h₂ := money_pos e
  have h₃ := coef_pos a
  have h₄ := coef_pos g
  field_simp
  linarith only [he]

def above (s i j : ℕ) := decide (s ≤ i+j)
def below (s i j : ℕ) := decide (i+j ≤ s)

def H3 := baseF*baseF*baseF
def H2 := baseF*baseF
def R2 := baseB*baseB
def R3 := baseB*baseB*baseB
def U3 := H2*baseB
def V3 := R2*baseF
def U2 := baseF*baseB

theorem rate10 : approved H4 H3 76 57 4 3 6400 1 0 true (above 49) = true := by decide +kernel
theorem rate11 : approved H4 U3 76 57 4 3 6000 1 0 true (above 68) = true := by decide +kernel
theorem rate12 : approved H4 V3 76 57 4 3 210 1 0 false (above 87) = true := by decide +kernel
theorem rate13 : approved H4 R3 76 57 4 3 170 1 0 false (above 106) = true := by decide +kernel
theorem rate14 : approved H4 R3 76 57 4 3 50 0 2 false (below 8) = true := by decide +kernel
theorem rate30 : approved H3 H2 57 38 3 2 140 0 0 false (above 46) = true := by decide +kernel
theorem rate31 : approved H3 U2 57 38 3 2 74 0 0 false (above 65) = true := by decide +kernel
theorem rate32 : approved H3 R2 57 38 3 2 65 0 0 false (above 84) = true := by decide +kernel
theorem rate50 : approved H2 baseF 38 19 2 1 40 0 0 false (above 43) = true := by decide +kernel


variable {b : ℕ} {t : ℤ} {T : Finset (ℕ × ℕ)}

theorem buy {a g : ℕ} {cond : ℕ → ℕ → Bool}
    (ho : Odd b) (h₁ : P.len < b) (h₂ : Q.len < b)
    (hp : Codes P d x) (hq : Codes Q e y) (hl : d≤4) (hk : e≤4)
    (hh : approved x y P.len Q.len d e r a g f cond = true)
    (ht : T ⊆ P.link Q b false t) (hc : ∀ ij ∈ T, cond ij.1 ij.2 = true) :
    (∑ ij ∈ T, (ampl f ij.1:ℝ)*(P.a ij.1*Q.a ij.2)) ≤
      ((r:ℝ)/1000) * Real.sqrt (reserved P (coefA a) * reserved Q (coefA g)) := by
  refine Tape.pairing ho h₁ h₂ ht _ _ (fun i _ => ampl f i)
    (fun _ _ => coef_nn _ _) (fun _ _ => coef_nn _ _) (by positivity) ?_
  intro i j hij
  obtain ⟨hi,hj,_⟩ := P.linked Q (ht hij)
  exact certified hp hq hl hk hh hi hj (hc _ hij)

theorem charge_buy {a g : ℕ} {cond : ℕ → ℕ → Bool}
    (ho : Odd b) (h₁ : P.len < b) (h₂ : Q.len < b)
    (hp : Codes P d x) (hq : Codes Q e y) (hl : d≤4) (hk : e≤4)
    (hh : approved x y P.len Q.len d e r a g false cond = true)
    (hc : ∀ ij ∈ P.link Q b false t, cond ij.1 ij.2 = true) :
    P.charge Q b false t ≤ ((r:ℝ)/1000) *
      Real.sqrt (reserved P (coefA a) * reserved Q (coefA g)) := by
  simpa only [ampl,Bool.false_eq_true,↓reduceIte,Nat.cast_one,one_mul,charge] using
    buy ho h₁ h₂ hp hq hl hk hh (Subset.refl _) hc

theorem paid_all (P : Tape) : reserved P (coefA 0) = P.flux := reserved_all P

theorem paid_extra (u : ℕ → ℂ) : reserved (four u) (coefA 1) = excess u := rfl

theorem paid_lead (u : ℕ → ℂ) :
    reserved (revThree u) (coefA 2) * evenMass u ≤ excess u := lead_cost u

theorem collision (hb : 101 ≤ b) (ht : Odd t) {L : ℕ} (ht' : |t| ≤ 101-2*(L:ℤ))
    {ij : ℕ × ℕ} (h : ij ∈ P.link Q b false t) :
    P.off+Q.off+L ≤ ij.1+ij.2 ∨ ij.1+ij.2+L ≤ P.off+Q.off := by
  obtain ⟨_,_,hh⟩ := P.linked Q h
  simp only [Tape.key,freqSign,Bool.false_eq_true,↓reduceIte] at hh
  rw [abs_le] at ht'
  obtain ⟨k,hk⟩ := ht
  by_contra! hn
  have := small_zero hh (by omega) (by omega)
  omega

theorem meet (hb : 101 ≤ b) (ht : Odd t) {L : ℕ} (ht' : |t| ≤ 101-2*(L:ℤ))
    (hl : P.off+Q.off < L) :
    ∀ ij ∈ P.link Q b false t, above (P.off+Q.off+L) ij.1 ij.2 = true := by
  intro ij hij
  exact decide_eq_true ((collision hb ht ht' hij).resolve_right (by omega))

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape

def linkVal (l d : ℕ) : ℕ :=
  if d=0 then (if l=1 then 0 else 2)
  else if d=1 then (if l=2 then 0 else 1)
  else if d=2 then (if l=1 then 1 else 0)
  else if d=3 then (if l=2 then 1 else 0) else 0

def kernelNat (i j l : ℕ) :=
  5*linkVal l (i-j+(j-i)) + (linkVal l (i+j) + if 98 ≤ i+j then linkVal l 0 else 0)

def vector (i : ℕ) := part 20 i
  0x5000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000500005000050000600007000090000c000110001b0002b000490007a000cc00152002250036900548007df00b3700f45012770138d01158

def subtotal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => subtotal f n + f n

theorem subtotal_sum (f : ℕ → ℕ) (n : ℕ) : subtotal f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih => rw [subtotal,ih,sum_range_succ]

def costNat (i l : ℕ) :=
  subtotal (fun j => 100 * vector j * part 192 j H3 * kernelNat i j l) 58

def validRow (i : ℕ) :=
  let a := costNat i 0
  let s := costNat i 1
  let d := costNat i 2
  let q := 78 * vector i * money 3
  decide (0 < vector i ∧ a ≤ 32*q ∧ d ≤ 40*q ∧ s^2 ≤ (32*q-a)*(40*q-d))

theorem validAll : every validRow 58 = true := by decide +kernel

theorem validGet {i : ℕ} (hi : i<58) :
    let q := 78 * vector i * money 3
    0 < vector i ∧ costNat i 0 ≤ 32*q ∧ costNat i 2 ≤ 40*q ∧
    costNat i 1 ^2 ≤ (32*q-costNat i 0)*(40*q-costNat i 2) :=
  of_decide_eq_true (every_get validAll _ hi)


def costR (i l : ℕ) := (costNat i l:ℝ)
def factorR (i : ℕ) := 78*(vector i:ℝ)*money 3

theorem row_bounds (i : ℕ) (hi : i<58) :
    0 < (vector i:ℝ) ∧ costR i 0 ≤ 32*factorR i ∧ costR i 2 ≤ 40*factorR i ∧
    costR i 1 ^2 ≤ (32*factorR i-costR i 0)*(40*factorR i-costR i 2) := by
  obtain ⟨hp,h1,h2,h3⟩ := validGet hi
  unfold factorR costR
  refine ⟨by exact_mod_cast hp,by exact_mod_cast h1,by exact_mod_cast h2,?_⟩
  have ht := Nat.cast_le (α:=ℝ) |>.mpr h3
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_sub h2] at ht
  push_cast at ht
  exact ht

theorem row_psd {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t^2 ≤ r*s) (x y : ℝ) :
    2*t*x*y ≤ r*x^2+s*y^2 := by
  have hm : (2*t*x*y)^2 ≤ (r*x^2+s*y^2)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht
      (by positivity : (0:ℝ) ≤ x^2*y^2),sq_nonneg (r*x^2-s*y^2)]
  exact le_of_sq_le_sq hm (by positivity)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape

def binary (A D : ℝ) (c : ℕ → ℕ) : ℝ :=
  (c 0:ℝ)*A^2 + 2*(c 1:ℝ)*A*D + (c 2:ℝ)*D^2

def disk (A D : ℝ) (i j : ℕ) := binary A D (kernelNat i j)

theorem disk_nn {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (i j : ℕ) :
    0 ≤ disk A D i j := by unfold disk binary; positivity

theorem disk_sym (A D : ℝ) (i j : ℕ) : disk A D i j = disk A D j i := by
  unfold disk
  congr 1
  funext l
  rw [kernelNat,kernelNat,Nat.add_comm (i-j),Nat.add_comm i j]

theorem real_row (A D : ℝ) (i : ℕ) (hi : i<58) :
    binary A D (costNat i) ≤ factorR i * (32*A^2 + 40*D^2) := by
  obtain ⟨_,ha,hd,he⟩ := row_bounds i hi
  have hx := row_psd (sub_nonneg.mpr ha) (sub_nonneg.mpr hd) he A D
  change costR i 0*A^2 + 2 * costR i 1 * A * D + costR i 2*D^2 ≤ _
  linarith only [hx]

def bulk (j : ℕ) := 100*vector j*part 192 j H3

theorem binary_sum (A D : ℝ) (i : ℕ) :
    binary A D (costNat i) = ∑ j ∈ range 58, (bulk j:ℝ)*disk A D i j := by
  simp only [binary,disk,costNat,subtotal_sum,Nat.cast_sum,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold bulk
  push_cast
  ring


theorem scaled_row (A D : ℝ) (u : ℕ → ℂ) {i : ℕ} (hi : i ∈ (three u).S) :
    (∑ j ∈ (three u).S, disk A D i j * ((vector j:ℝ)*(three u).w j)) ≤
      (78/100)*(32*A^2+40*D^2)*(vector i:ℝ) := by
  have hh : i < 58 := mem_range.mp hi
  have he := real_row A D i hh
  rw [binary_sum] at he
  have hq := money_pos 3
  apply le_of_mul_le_mul_left _ (show 0 < 100*(money 3:ℝ) by positivity)
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · refine sum_congr rfl fun j hj => ?_
    rw [(threeCode u).weight_eq (by decide) (show j ∈ (three u).S from hj)]
    unfold bulk H3
    push_cast
    field_simp
  unfold factorR
  ring

variable {P : Tape}

def side (P : Tape) (i j : ℕ) := P.v i / (vector i:ℝ) * (vector j * P.w j)

theorem exchange (P : Tape) {i j : ℕ} (hi : i ∈ P.S) (hj : j ∈ P.S)
    (hi' : 0 < (vector i:ℝ)) (hj' : 0 < (vector j:ℝ)) :
    2*(P.a i * P.a j) ≤ side P i j + side P j i := by
  have vi := P.vn _ hi
  have vj := P.vn _ hj
  have wi := P.wn _ hi
  have wj := P.wn _ hj
  have hx : (P.a i*P.a j)^2 ≤ side P i j * side P j i := by
    rw [mul_pow]
    refine (mul_le_mul (P.pay i hi) (P.pay j hj) (sq_nonneg _) (mul_nonneg wi vi)).trans_eq ?_
    unfold side
    field_simp
  simpa using row_psd (by unfold side;positivity) (by unfold side;positivity) hx 1 1

theorem schur (P : Tape) (h : P.len = 57) (K : ℕ → ℕ → ℝ)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (C : ℝ) (hr : ∀ i ∈ P.S,
      (∑ j ∈ P.S, K i j*((vector j:ℝ)*P.w j)) ≤ C*(vector i:ℝ)) :
    ∑ i ∈ P.S, ∑ j ∈ P.S, K i j * (P.a i * P.a j) ≤ C * P.flux := by
  let term (i j : ℕ) := K i j * side P i j
  have hv (i : ℕ) (hi : i ∈ P.S) : 0 < (vector i:ℝ) := by
    have := len_lt hi
    exact (row_bounds i (by omega)).1
  have h1 (i : ℕ) (hi : i ∈ P.S) :
      ∑ j ∈ P.S, term i j ≤ C*P.v i := by
    have hm := mul_le_mul_of_nonneg_left (hr i hi)
      (div_nonneg (P.vn i hi) (hv i hi).le)
    rw [mul_sum] at hm
    refine le_trans (le_of_eq ?_) (hm.trans_eq ?_)
    · refine sum_congr rfl fun j _ => ?_
      dsimp only [term]
      rw [side,mul_left_comm]
    have := hv i hi
    field_simp
  have h2 (i : ℕ) (hi : i ∈ P.S) (j : ℕ) (hj : j ∈ P.S) :
      2*(K i j * (P.a i * P.a j)) ≤ term i j + term j i := by
    dsimp only [term]
    rw [hs j,←mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exchange P hi hj (hv i hi) (hv j hj)) (hk i j)
  have he := sum_le_sum fun i hi => sum_le_sum (h2 i hi)
  simp only [←mul_sum,sum_add_distrib] at he
  have h3 := sum_le_sum h1
  rw [←mul_sum] at h3
  rw [sum_comm (f:=fun i j => term j i)] at he
  unfold flux
  linarith only [he,h3]

theorem schur_disk (A D : ℝ) (ha : 0 ≤ A) (hd : 0 ≤ D) (u : ℕ → ℂ) :
    ∑ i ∈ (three u).S, ∑ j ∈ (three u).S, disk A D i j *
      ((three u).a i * (three u).a j) ≤
    (78/100)*(32*A^2 + 40*D^2)*evenMass u^3 := by
  rw [←three_flux]
  exact schur (three u) rfl _ (disk_nn ha hd) (disk_sym _ _) _ (fun i => scaled_row A D u)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape
variable {b n : ℕ} [NeZero b] {F G : ℕ → ℂ} {L M : ℝ}

def Window (b n : ℕ) (F : ℕ → ℂ) (L : ℝ) :=
  ∀ t : ℤ, (∃ k : ℤ, t = 2*k+n) → |t| ≤ 3*(n:ℤ) →
  ‖mean b (fun j => F j * phase b j t)‖ ≤ L

theorem mean_add (b : ℕ) (F G : ℕ → ℂ) :
    mean b (fun j => F j + G j) = mean b F + mean b G := by
  simp only [mean,sum_add_distrib,mul_add]
theorem mean_scale (b : ℕ) (a : ℂ) (F : ℕ → ℂ) :
    mean b (fun j => a*F j) = a*mean b F := by
  rw [mean,mean,←mul_sum,mul_left_comm]
theorem mean_conj (b : ℕ) (F : ℕ → ℂ) :
    mean b (fun j => conj (F j)) = conj (mean b F) := by
  simp [mean,map_sum]

theorem Window.plus (hf : Window b n F L) (hg : Window b n G M) :
    Window b n (fun j => F j+G j) (L+M) := by
  intro t ht hu
  simp only [add_mul,mean_add]
  exact (norm_add_le ..).trans (add_le_add (hf _ ht hu) (hg _ ht hu))

theorem Window.cmul (hf : Window b n F L) (a : ℂ) :
    Window b n (fun j => a*F j) (‖a‖*L) := by
  intro t ht hu
  simp only [mul_assoc,mean_scale,norm_mul]
  exact mul_le_mul_of_nonneg_left (hf _ ht hu) (norm_nonneg _)

theorem Window.times (hf : Window b n F L) (a : ℝ) (ha : 0 ≤ a) :
    Window b n (fun j => (a:ℂ)*F j) (a*L) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using hf.cmul (a:ℂ)

theorem Window.flip (hf : Window b n F L) :
    Window b n (fun j => conj (F j)) L := by
  rintro t ⟨k,hk⟩ hu
  have hh := hf (-t) ⟨-k-(n:ℤ),by omega⟩ (by rw [abs_neg];exact hu)
  simp_rw [show ∀ j, conj (F j) * phase b j t = conj (F j * phase b j (-t)) by
    intro j;rw [phase_neg,map_mul,starRingEnd_self_apply]]
  rwa [mean_conj,Complex.norm_conj]

theorem Window.change (hf : Window b n F L) (h : ∀ j, F j=G j) (hm : L ≤ M) :
    Window b n G M := by
  rw [←funext h]
  exact fun t ht hu => (hf _ ht hu).trans hm

theorem Window.shift (hf : Window b (n+1) F L) {s : ℤ} (hs : Odd s) (hv : |s| ≤ 3) :
    Window b n (fun j => F j * phase b j s) L := by
  rintro t ⟨k,hk⟩ hu
  obtain ⟨l,hl⟩ := hs
  rw [abs_le] at hu hv
  simp only [mul_assoc,←phase_add]
  exact hf (s+t) ⟨l+k,by omega⟩ (by rw [abs_le];omega)

theorem dEval_expand (b : ℕ) (a d : ℂ) (j : ℕ) :
    (dEval b a d j:ℂ) = a*phase b j 1+conj a*phase b j (-1) +
      (d*phase b j 3+conj d*phase b j (-3)) := by
  rw [phase_neg,phase_neg,← map_mul,←map_mul,Complex.add_conj,Complex.add_conj,dEval]
  push_cast
  ring

theorem d_scale (a d : ℂ) :
    ‖a‖+‖a‖+(‖d‖+‖d‖) ≤ (475/1000)*Real.sqrt (dMass a d) := by
  have hh : 0 ≤ dMass a d := by unfold dMass; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,Real.sq_sqrt hh,dMass]
  nlinarith only [sq_nonneg (4*‖a‖-5*‖d‖),sq_nonneg ‖a‖,sq_nonneg ‖d‖]


theorem Window.nn (hf : Window b n F L) : 0 ≤ L :=
  (norm_nonneg _).trans (hf n ⟨0,by omega⟩ (by rw [abs_le];omega))

theorem Window.step (hf : Window b (n+1) F L) (a d : ℂ) :
    Window b n (fun j => F j*(dEval b a d j:ℂ)) ((475/1000*Real.sqrt (dMass a d))*L) := by
  have h1 := (hf.shift (s:=1) ⟨0,by norm_num⟩ (by norm_num)).cmul a
  have h2 := (hf.shift (s:=-1) ⟨-1,by norm_num⟩ (by norm_num)).cmul (conj a)
  have h3 := (hf.shift (s:=3) ⟨1,by norm_num⟩ (by norm_num)).cmul d
  have h4 := (hf.shift (s:=-3) ⟨-2,by norm_num⟩ (by norm_num)).cmul (conj d)
  refine ((h1.plus h2).plus (h3.plus h4)).change ?_ ?_
  · intro j
    rw [dEval_expand]
    ring
  rw [Complex.norm_conj,Complex.norm_conj,←add_mul,←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (d_scale a d) hf.nn

theorem Window.total (hf : Window b n F L) (a d : ℂ) :
    ‖mean b (fun j => F j*(dEval b a d j:ℂ)^n)‖ ≤
      (475/1000*Real.sqrt (dMass a d))^n * L := by
  induction n generalizing F L with
  | zero =>
    have he := hf 0 ⟨0,by simp⟩ (by simp)
    simpa [phase,e] using he
  | succ n ih =>
    have he := ih (hf.step a d)
    simpa only [pow_succ',mul_assoc,mul_left_comm,mul_comm] using he

theorem Window.real {A : ℕ → ℝ} (hf : Window b n (fun j => (A j:ℂ)) L) (a d : ℂ) :
    avg b (fun j => A j*dEval b a d j ^n) ≤
      (475/1000*Real.sqrt (dMass a d))^n * L := by
  have hh := (Complex.re_le_norm _).trans (hf.total a d)
  simpa only [re_mean,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re] using hh

theorem d_abs (b : ℕ) (a d : ℂ) (j : ℕ) :
    |dEval b a d j| ≤ (475/1000)*Real.sqrt (dMass a d) := by
  rw [← Real.norm_eq_abs,←Complex.norm_real,dEval_expand]
  refine le_trans (norm_add_le ..) ?_
  refine (add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_
  simpa only [norm_mul,phase_norm,mul_one,Complex.norm_conj] using d_scale a d

theorem Window.for_pair (P Q : Tape) (hn : Odd n)
    (he : ∀ t, Odd t → |t| ≤ 3*(n:ℤ) → P.charge Q b false t ≤ L) :
    Window b n (fun j => P.plot b j * Q.plot b j) L := by
  rintro t ⟨k,hk⟩ hv
  obtain ⟨s,hs⟩ := hn
  exact (P.trace_bound Q false t).trans (he t ⟨k+s,by omega⟩ hv)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape

def dKernel (A D : ℝ) (k : ℕ) := binary A D (fun l => linkVal l k)

theorem kd0 (A D : ℝ) : dKernel A D 0 = 2*(A^2+D^2) := by
  norm_num [dKernel,binary,linkVal]
  ring
theorem kd1 (A D : ℝ) : dKernel A D 1 = A^2+2*A*D := by
  norm_num [dKernel,binary,linkVal]
theorem kd2 (A D : ℝ) : dKernel A D 2 = 2*A*D := by
  norm_num [dKernel,binary,linkVal]
theorem kd3 (A D : ℝ) : dKernel A D 3 = D^2 := by
  norm_num [dKernel,binary,linkVal]
theorem kdOther (A D : ℝ) {i : ℕ} (h : 3 < i) : dKernel A D i = 0 := by
  simp [dKernel,binary,linkVal,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 3 by omega]

theorem kd_nonneg {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (k : ℕ) : 0 ≤ dKernel A D k := by
  unfold dKernel binary
  positivity

theorem disk_expand (A D : ℝ) (i j : ℕ) :
    disk A D i j = 5*dKernel A D (i-j+(j-i)) + (dKernel A D (i+j) +
       if 98 ≤ i+j then dKernel A D 0 else 0) := by
  unfold disk binary kernelNat dKernel
  split <;> unfold binary <;> push_cast <;> ring

variable {b : ℕ} [NeZero b]

def packet (b : ℕ) (a d : ℂ) (s : ℤ) := mean b fun j => phase b j (2*s)*(dEval b a d j:ℂ)^2

def mid (a d : ℂ) := 2*(a * conj a + d * conj d)
def oneBand (a d : ℂ) := a^2 + 2*conj a*d
def twoBand (a d : ℂ) := 2*a*d
def threeBand (d : ℂ) := d^2

theorem mat_exp (z w x y : ℂ) :
    (z+w+x+y)^2 =
      2*(z*w+x*y)+(z^2+2*w*x)+(w^2+2*z*y)+2*z*x+2*w*y+x^2+y^2 := by ring

theorem wave_exp (b j : ℕ) (a d : ℂ) :
    (dEval b a d j:ℂ)^2 =
      mid a d * phase b j 0 + oneBand a d * phase b j 2 + conj (oneBand a d) * phase b j (-2) +
      twoBand a d * phase b j 4 + conj (twoBand a d) * phase b j (-4) +
      threeBand d * phase b j 6 + conj (threeBand d) * phase b j (-6) := by
  rw [dEval_expand,← add_assoc,mat_exp]
  simp only [mid,oneBand,twoBand,threeBand,map_add,map_mul,map_pow,map_ofNat,
    starRingEnd_self_apply]
  rw [show phase b j 0 = 1 by simp [phase,e]]
  have h (k l : ℤ) := (phase_add b j k l).symm
  have h1 : phase b j 1 * phase b j (-1) = 1 := by rw [h];norm_num [phase,e]
  have h3 : phase b j 3 * phase b j (-3) = 1 := by rw [h];norm_num [phase,e]
  rw [mul_mul_mul_comm a _ (conj a),mul_mul_mul_comm d _ (conj d),h1,h3]
  simp only [mul_pow,show ∀ x : ℂ, x^2=x*x from fun _ => pow_two _,mul_one]
  rw [show phase b j 2 = phase b j 1 * phase b j 1 by rw [h];rfl,
    show phase b j (-2) = phase b j (-1) * phase b j (-1) by rw [h];rfl,
    show phase b j 4 = phase b j 1 * phase b j 3 by rw [h];rfl,
    show phase b j (-4) = phase b j (-1) * phase b j (-3) by rw [h];rfl,
    show phase b j 6 = phase b j 3 * phase b j 3 by rw [h];rfl,
    show phase b j (-6) = phase b j (-3) * phase b j (-3) by rw [h];rfl]
  have hm : phase b j (-1) * phase b j 3 = phase b j 1 * phase b j 1 := by rw [h,h];rfl
  have hn : phase b j 1 * phase b j (-3) = phase b j (-1) * phase b j (-1) := by rw [h,h];rfl
  linear_combination (2*conj a*d)*hm + (2*a*conj d)*hn


theorem extract (ho : Odd b) (hb : 101 ≤ b) (s i : ℤ) (hs : |s| < 98) (hi : |i| ≤ 3)
    (z : ℂ) :
    mean b (fun j => phase b j (2*s)*(z*phase b j (2*i))) = if s = -i then z else 0 := by
  have he : ((b:ℤ) ∣ 2*s+2*i) ↔ s = -i := by
    rw [←mul_add,←add_eq_zero_iff_eq_neg]
    refine ⟨fun hd => small_zero (take_two ho hd) ?_ ?_,fun hh => by simp [hh]⟩ <;>
      rw [abs_lt] at hs <;> rw [abs_le] at hi <;> omega
  simp only [mul_left_comm (phase _ _ _) z,←phase_add,mean_scale,mean_phase,he]
  split <;> simp

theorem packet_formula (ho : Odd b) (hb : 101 ≤ b) (a d : ℂ) (s : ℤ) (hs : |s| < 98) :
    packet b a d s =
      (if s=0 then mid a d else 0) +
      (if s= -1 then oneBand a d else 0) + (if s=1 then conj (oneBand a d) else 0) +
      (if s= -2 then twoBand a d else 0) + (if s=2 then conj (twoBand a d) else 0) +
      (if s= -3 then threeBand d else 0) + (if s=3 then conj (threeBand d) else 0) := by
  simp only [packet,wave_exp,mul_add,mean_add]
  have he := fun (i : ℤ) (hi : |i| ≤ 3) => extract ho hb s i hs hi
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  have h4 := he (-1) (by decide)
  have h5 := he (-2) (by decide)
  have h6 := he (-3) (by decide)
  norm_num only [neg_neg,neg_zero,mul_zero,mul_one,show (2:ℤ)*2=4 from rfl,show (2:ℤ)*3=6 from rfl,
    mul_neg] at h0 h1 h2 h3 h4 h5 h6
  rw [h0,h1,h4,h2,h5,h3,h6]

theorem mid_eq (a d : ℂ) : mid a d = (dKernel ‖a‖ ‖d‖ 0:ℂ) := by
  rw [mid,kd0,Complex.mul_conj',Complex.mul_conj']
  push_cast
  rfl

theorem one_bound (a d : ℂ) : ‖oneBand a d‖ ≤ dKernel ‖a‖ ‖d‖ 1 := by
  rw [oneBand,kd1]
  exact (norm_add_le ..).trans_eq (by simp [norm_mul,norm_pow])

theorem two_norm (a d : ℂ) : ‖twoBand a d‖ = dKernel ‖a‖ ‖d‖ 2 := by
  simp [twoBand,kd2,norm_mul]
theorem three_norm (a d : ℂ) : ‖threeBand d‖ = dKernel ‖a‖ ‖d‖ 3 := by
  simp [threeBand,kd3,norm_pow]

theorem packet_local (ho : Odd b) (hb : 101 ≤ b) (a d : ℂ) (s : ℤ) (hs : |s| < 98) :
    ‖packet b a d s‖ ≤ dKernel ‖a‖ ‖d‖ s.natAbs := by
  rw [packet_formula ho hb a d s hs]
  by_cases hl : |s| ≤ 3
  · rw [abs_le] at hl
    obtain ⟨h₁,h₂⟩ := hl
    interval_cases s <;>
      norm_num only [↓reduceIte,Int.natAbs_neg,Int.natAbs_natCast,add_zero,zero_add,Complex.norm_conj] <;>
      first | exact one_bound a d | exact (two_norm a d).le | exact (three_norm a d).le
            | rw [mid_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
                (kd_nonneg (norm_nonneg _) (norm_nonneg _) _)]
  have h := not_le.mp hl
  rw [lt_abs] at h
  split_ifs <;> first | omega | simp [kd_nonneg (norm_nonneg a) (norm_nonneg d)]


theorem mean_norm (b : ℕ) (F : ℕ → ℂ) : ‖mean b F‖ ≤ avg b (fun j => ‖F j‖) := by
  rw [mean,avg,norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem packet_all (ho : Odd b) (hb : 101 ≤ b) (a d : ℂ) (s : ℤ) :
    ‖packet b a d s‖ ≤ dKernel ‖a‖ ‖d‖ 0 := by
  have he : avg b (fun j => dEval b a d j ^2) = dKernel ‖a‖ ‖d‖ 0 := by
    have hx := congrArg Complex.re (packet_formula ho hb a d 0 (by norm_num))
    rw [packet,re_mean] at hx
    norm_num [show ∀ j, phase b j 0=1 by simp [phase,e],←Complex.ofReal_pow,mid_eq] at hx
    exact hx
  refine (mean_norm _ _).trans_eq ?_
  simpa only [norm_mul,phase_norm,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using he

theorem packet_sum (ho : Odd b) (hb : 101 ≤ b) (a d : ℂ) (i j : ℕ) :
    ‖packet b a d (i+j)‖ ≤ dKernel ‖a‖ ‖d‖ (i+j) +
      if 98 ≤ i+j then dKernel ‖a‖ ‖d‖ 0 else 0 := by
  split
  · exact (packet_all ho hb a d _).trans
      (le_add_of_nonneg_left (kd_nonneg (norm_nonneg _) (norm_nonneg _) _))
  rw [add_zero]
  simpa only [←Int.natCast_add,Int.natAbs_natCast] using packet_local ho hb a d (i+j) (by rw [abs_lt];omega)

theorem packet_neg (ho : Odd b) (hb : 101 ≤ b) (a d : ℂ)
    {i j : ℕ} (hi : i ≤ 57) (hj : j ≤ 57) :
    ‖packet b a d ((i:ℤ)-j)‖ ≤ dKernel ‖a‖ ‖d‖ (i-j+(j-i)) := by
  have hh := packet_local ho hb a d ((i:ℤ)-j) (by rw [abs_lt];omega)
  rwa [show ((i:ℤ)-j).natAbs=i-j+(j-i) by omega] at hh

theorem packet_disk (ho : Odd b) (hb : 101 ≤ b) (a d : ℂ)
    {i j : ℕ} (hi : i ≤ 57) (hj : j ≤ 57) :
    5*‖packet b a d ((i:ℤ)-j)‖ + ‖packet b a d (↑i+↑j)‖ ≤ disk ‖a‖ ‖d‖ i j := by
  rw [disk_expand]
  exact add_le_add (mul_le_mul_of_nonneg_left (packet_neg ho hb a d hi hj) (by norm_num))
    (packet_sum ho hb a d i j)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape

variable (u : ℕ → ℂ) {b n d e x y r L : ℕ} [NeZero b] {P Q : Tape}

theorem rev2Code : Codes (revTwo u) 2 R2 := (bCode u).joint (bCode u)
theorem rev3Code : Codes (revThree u) 3 R3 := (rev2Code u).joint (bCode u)
theorem mixedCode : Codes (mixed u) 2 U2 := (fCode u).joint (bCode u)
theorem rightCode : Codes (rightThree u) 3 U3 := (twoCode u).joint (bCode u)
theorem leftCode : Codes (leftThree u) 3 V3 := (rev2Code u).joint (fCode u)

theorem short_bound (hb : 101 ≤ b) (ho : Odd b)
    (h₁ : P.len < 101) (h₂ : Q.len < 101) (hp : Codes P d x) (hq : Codes Q e y)
    (hl : d≤4) (hk : e≤4) (hn : Odd n) (hs : 3*n+2*L ≤ 101) (ht : P.off+Q.off < L)
    (hh : approved x y P.len Q.len d e r 0 0 false (above (P.off+Q.off+L)) = true) :
    Window b n (fun j => P.plot b j * Q.plot b j)
      ((r:ℝ)/1000 * Real.sqrt (P.flux * Q.flux)) := by
  apply Window.for_pair P Q hn
  intro t he hu
  have hm := charge_buy ho (h₁.trans_le hb) (h₂.trans_le hb) hp hq hl hk hh
    (meet hb he (by omega) ht)
  rwa [paid_all,paid_all] at hm

theorem short_zero (hb : 101 ≤ b) (hn : Odd n) (hs : 3*n+2*L ≤ 101)
    (ht : P.off+Q.off < L) (hl : P.len+Q.len < P.off+Q.off+L) :
    Window b n (fun j => P.plot b j * Q.plot b j) 0 := by
  apply Window.for_pair P Q hn
  intro t he hu
  have ht' : P.link Q b false t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hm := of_decide_eq_true (meet hb he (by omega) ht r hr)
    obtain ⟨h1,h2,_⟩ := P.linked Q hr
    have := len_lt h1
    have := len_lt h2
    omega
  rw [charge,ht',sum_empty]

def budget (u : ℕ → ℂ) (n : ℕ) := Real.sqrt (evenMass u ^ n)


theorem mixed_flux : (mixed u).flux = evenMass u ^2 := by
  rw [mixed,flux_joint,forward_flux,backward_flux,sq]

theorem revTwo_flux : (revTwo u).flux = evenMass u ^2 := by
  rw [revTwo,flux_joint,backward_flux,sq]

theorem window30 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 3 (fun j => (three u).plot b j * (two u).plot b j)
      (140/1000 * budget u 5) := by
  have he := short_bound hb ho (by exact (by decide : 57<101)) (by exact (by decide : 38<101))
    (threeCode u) (twoCode u) (by decide) (by decide) (show Odd 3 from ⟨1,rfl⟩)
    (L:=46) (by decide) (by exact (by decide : 0<46)) (r:=140) rate30
  refine he.change (fun _ => rfl) (le_of_eq ?_)
  simp only [budget,three_flux,two_flux,Nat.cast_ofNat]
  congr 2
  ring

theorem window31 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 3 (fun j => (three u).plot b j * (mixed u).plot b j)
      (74/1000 * budget u 5) := by
  have he := short_bound hb ho (by exact (by decide : 57<101)) (by exact (by decide : 38<101))
    (threeCode u) (mixedCode u) (by decide) (by decide) (show Odd 3 from ⟨1,rfl⟩)
    (L:=46) (by decide) (by exact (by decide : 19<46)) (r:=74) rate31
  refine he.change (fun _ => rfl) (le_of_eq ?_)
  simp only [budget,three_flux,mixed_flux,Nat.cast_ofNat]
  congr 2
  ring

theorem window32 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 3 (fun j => (three u).plot b j * (revTwo u).plot b j)
      (65/1000 * budget u 5) := by
  have he := short_bound hb ho (by exact (by decide : 57<101)) (by exact (by decide : 38<101))
    (threeCode u) (rev2Code u) (by decide) (by decide) (show Odd 3 from ⟨1,rfl⟩)
    (L:=46) (by decide) (by exact (by decide : 38<46)) (r:=65) rate32
  refine he.change (fun _ => rfl) (le_of_eq ?_)
  simp only [budget,three_flux,revTwo_flux,Nat.cast_ofNat]
  congr 2
  ring

theorem window50 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 5 (fun j => (two u).plot b j * (forward u).plot b j)
      (40/1000 * budget u 3) := by
  have he := short_bound hb ho (by exact (by decide : 38<101)) (by exact (by decide : 19<101))
    (twoCode u) (fCode u) (by decide) (by decide) (show Odd 5 from ⟨2,rfl⟩)
    (L:=43) (by decide) (by exact (by decide : 0<43)) (r:=40) rate50
  refine he.change (fun _ => rfl) (le_of_eq ?_)
  simp only [budget,two_flux,forward_flux,Nat.cast_ofNat]
  congr 2

theorem window51 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 5 (fun j => (two u).plot b j * (backward u).plot b j)
      (0) := by
  exact short_zero hb ⟨2,rfl⟩ (L:=43) (by decide) (by exact (by decide : 19<43))
    (by exact (by decide : 57<62))


theorem mean_swap {ι : Type} (T : Finset ι) (f : ℕ → ι → ℂ) :
    mean b (fun j => ∑ i ∈ T, f j i) = ∑ i ∈ T, mean b (fun j => f j i) := by
  rw [mean,sum_comm,mul_sum]
  rfl

theorem window70 (hb : 101 ≤ b) :
    Window b 7 (evenEval b u) 0 := by
  rintro t ⟨k,hk⟩ ht
  rw [abs_le] at ht
  have hh (i : ℕ) (hi : i ∈ range 20) : ¬ (b:ℤ) ∣ 2*(i:ℤ)+t := by
    intro he
    rw [mem_range] at hi
    have := small_zero he (by omega) (by omega)
    omega
  simp only [evenEval,sum_mul,mul_assoc,←phase_add,mean_swap,mean_scale,mean_phase]
  rw [sum_eq_zero fun i hi => by rw [ite_eq_right (hh i hi),mul_zero,mul_zero],norm_zero]

theorem symm_power {F : ℕ → ℂ} {G : ℕ → ℝ} {L A : ℝ}
    (hf : Window b n F L) (ha : 0 ≤ A)
    (hg : ∀ j, (A:ℂ)*(F j + conj (F j)) = G j) :
    Window b n (fun j => (G j:ℂ)) (A*(L+L)) :=
  ((hf.plus hf.flip).times A ha).change hg le_rfl

theorem edge7 (hb : 101 ≤ b) (a d : ℂ) :
    avg b (fun j => (evenEval b u j).re * dEval b a d j ^7) ≤ 0 := by
  have hh : Window b 7 (fun j => ((evenEval b u j).re:ℂ)) (1/2*(0+0)) :=
    symm_power (G:=fun j => (evenEval b u j).re) (window70 u hb) (by norm_num)
      (fun j => by rw [Complex.add_conj];push_cast;ring)
  simpa using Window.real (A:=fun j => (evenEval b u j).re) hh a d


theorem fifth_sym (z : ℂ) :
    let F := z^3*z^2+5*(z^3*(z*conj z))+10*(z^3*(conj z*conj z))
    ((1/32:ℝ):ℂ) * (F+conj F) = (↑(z.re^5):ℂ) := by
  have he : (z.re:ℂ) = (z+conj z)/2 := by rw [Complex.add_conj];push_cast;ring
  simp only [map_add,map_mul,map_pow,map_ofNat,starRingEnd_self_apply]
  push_cast
  rw [he]
  ring

theorem third_sym (z : ℂ) :
    let F := z^2*z+3*(z^2*conj z)
    ((1/8:ℝ):ℂ) * (F+conj F) = (↑(z.re^3):ℂ) := by
  have he : (z.re:ℂ) = (z+conj z)/2 := by rw [Complex.add_conj];push_cast;ring
  simp only [map_add,map_mul,map_pow,map_ofNat,starRingEnd_self_apply]
  push_cast
  rw [he]
  ring

theorem peak3 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 3 (fun j => (↑((evenEval b u j).re^5):ℂ)) (725/10000 * budget u 5) := by
  have hh := ((window30 u hb ho).plus ((window31 u hb ho).times 5 (by norm_num))).plus
    ((window32 u hb ho).times 10 (by norm_num))
  refine (symm_power (G:=fun j => (evenEval b u j).re^5) hh (A:=1/32)
    (by norm_num) ?_).change (fun _ => rfl) (le_of_eq (by ring))
  intro j
  simp only [three_plot,two_plot,mixed,revTwo,plot_joint,forward_plot,backward_plot,
    Complex.ofReal_ofNat]
  exact fifth_sym _


theorem peak5 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 5 (fun j => (↑((evenEval b u j).re^3):ℂ)) (1/100 * budget u 3) := by
  have hh := (window50 u hb ho).plus ((window51 u hb ho).times 3 (by norm_num))
  refine (symm_power (G:=fun j => (evenEval b u j).re^3) hh (A:=1/8)
    (by norm_num) ?_).change (fun _ => rfl) (le_of_eq (by ring))
  intro j
  simp only [two_plot,forward_plot,backward_plot,Complex.ofReal_ofNat]
  exact third_sym _

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape
variable {b : ℕ} [NeZero b]

def hit (b : ℕ) (P : Tape) (neg : Bool) (a d : ℂ) :=
  mean b (fun j => P.plot b j * rev neg (P.plot b j) * (dEval b a d j:ℂ)^2)

theorem hit_eq (P : Tape) (hp : P.off = 0) (neg : Bool) (a d : ℂ) :
    hit b P neg a d =
    ∑ i ∈ P.S, ∑ l ∈ P.S,
      (P.z i * rev neg (P.z l)) * packet b a d (i+freqSign neg l) := by
  have he (j i l : ℕ) :
      P.z i * phase b j (P.key i) * (rev neg (P.z l) * phase b j (freqSign neg (P.key l))) *
        (dEval b a d j:ℂ)^2 = (P.z i * rev neg (P.z l)) *
        (phase b j (2*(i+freqSign neg l)) * (dEval b a d j:ℂ)^2) := by
    rw [mul_mul_mul_comm (P.z i),←phase_add,mul_assoc]
    have hk : P.key i + freqSign neg (P.key l) = 2*(i+freqSign neg l) := by
      cases neg <;> simp [Tape.key,hp,freqSign] <;> ring
    rw [hk]
  simp only [hit,plot,rev_atPh]
  simp only [atPh,mul_sum,sum_mul]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  simp only [he,mean_swap,mean_scale,packet]

theorem hit_bound (P : Tape) (hp : P.off = 0) (neg : Bool) (a d : ℂ) :
    (hit b P neg a d).re ≤
    ∑ i ∈ P.S, ∑ l ∈ P.S,
      ‖packet b a d (i+freqSign neg l)‖ * (P.a i*P.a l) := by
  rw [hit_eq P hp,Complex.re_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Complex.re_sum]
  refine sum_le_sum fun l hl => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,rev_norm,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (P.zn i hi) (P.zn l hl) (norm_nonneg _) (P.an _ hi)) (norm_nonneg _)

theorem both_hits (ho : Odd b) (hb : 101 ≤ b) (P : Tape) (hp : P.off = 0)
    (hl : P.len = 57) (a d : ℂ) :
    5*(hit b P true a d).re + (hit b P false a d).re ≤
    ∑ i ∈ P.S, ∑ j ∈ P.S, disk ‖a‖ ‖d‖ i j * (P.a i * P.a j) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (hit_bound P hp true a d) (by norm_num : (0:ℝ)≤5))
    (hit_bound P hp false a d)).trans ?_
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right
    (packet_disk ho hb a d ((len_lt hi).trans_eq hl) ((len_lt hj).trans_eq hl))
    (mul_nonneg (P.an i hi) (P.an j hj))

theorem hit_neg (P : Tape) (a d : ℂ) :
    (hit b P true a d).re = avg b (fun j => ‖P.plot b j‖^2 * dEval b a d j ^2) := by
  simp only [hit,re_mean,rev,↓reduceIte,Complex.mul_conj',←Complex.ofReal_pow,
    ←Complex.ofReal_mul,Complex.ofReal_re]

theorem hit_pos (P : Tape) (a d : ℂ) :
    (hit b P false a d).re =
      avg b (fun j => (P.plot b j * P.plot b j).re * dEval b a d j ^2) := by
  simp only [hit,re_mean,rev,Bool.false_eq_true,↓reduceIte,←Complex.ofReal_pow,Complex.re_mul_ofReal]

theorem second_pay (ho : Odd b) (hb : 101 ≤ b) (u : ℕ → ℂ) (a d : ℂ) :
    avg b (fun j => (evenEval b u j).re^6 * dEval b a d j ^2) ≤
      13/100*(evenMass u^3*dMass a d) := by
  have he := (both_hits ho hb (three u) rfl rfl a d).trans
    (schur_disk _ _ (norm_nonneg a) (norm_nonneg d) u)
  rw [hit_neg,hit_pos] at he
  have ht := avg_mono (b:=b) (fun j =>
    mul_le_mul_of_nonneg_right (hex_major (evenEval b u j)) (sq_nonneg (dEval b a d j)))
  simp only [three_plot] at he
  simp only [mul_assoc (6⁻¹:ℝ),add_mul,mul_assoc (5:ℝ),div_eq_inv_mul,avg_scale,avg_add] at ht
  unfold dMass
  linarith only [ht,he]

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape
variable {b : ℕ} [NeZero b] {t : ℤ} {P Q : Tape}

theorem mirror_weight (P Q : Tape) (b : ℕ) (t : ℤ) :
    Q.weighted P b t =
    ∑ r ∈ P.link Q b false t, (r.2:ℝ)*(P.a r.1 * Q.a r.2) := by
  have hh (P Q : Tape) (r : ℕ × ℕ) (hr : r ∈ P.link Q b false t) :
      r.swap ∈ Q.link P b false t := by
    obtain ⟨hi,hj,hd⟩ := P.linked Q hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,?_⟩
    simpa only [freqSign,Bool.false_eq_true,↓reduceIte,Prod.fst_swap,Prod.snd_swap,
      Int.add_comm (P.key _)] using hd
  refine sum_bij' (fun r _ => r.swap) (fun r _ => r.swap)
    (hh _ _) (hh _ _) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro r hr
  simp [mul_comm]

theorem weighted_le (P Q : Tape) (b : ℕ) (t : ℤ) :
    P.weighted Q b t ≤ P.len * P.charge Q b false t := by
  rw [weighted,charge,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hi,hj,_⟩ := P.linked Q hr
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (len_lt hi))
    (mul_nonneg (P.an _ hi) (Q.an _ hj))

theorem bias_lb (P Q : Tape) (b : ℕ) (t : ℤ) {m : ℕ}
    (h : ∀ r ∈ P.link Q b false t, above m r.1 r.2 = true) :
    m * P.charge Q b false t ≤ P.weighted Q b t + Q.weighted P b t := by
  rw [charge,mul_sum,mirror_weight P Q,weighted,←sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hi,hj,_⟩ := P.linked Q hr
  rw [←add_mul,←Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (of_decide_eq_true (h r hr)))
    (mul_nonneg (P.an _ hi) (Q.an _ hj))


theorem bias_ub (P Q : Tape) (b : ℕ) (t : ℤ) :
    P.weighted Q b t ≤ 19*P.charge Q b false t +
      ∑ r ∈ P.link Q b false t, (ampl true r.1:ℝ)*(P.a r.1*Q.a r.2) := by
  rw [weighted,charge,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hi,hj,_⟩ := P.linked Q hr
  rw [←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (P.an _ hi) (Q.an _ hj))
  exact_mod_cast (show r.1 ≤ 19 + ampl true r.1 by simp [ampl];omega)

theorem weight_avg (P Q : Tape) (b : ℕ) [NeZero b] (t : ℤ) :
    P.weighted Q b t =
      avg b (fun j => (P.mark b j * Q.glow b j * phase b j t).re) := by
  rw [←re_mean b (fun j => P.mark b j * Q.glow b j * phase b j t),
    mark_trace,Complex.ofReal_re]

theorem glow_avg (P Q : Tape) (b : ℕ) [NeZero b] (t : ℤ) :
    P.charge Q b false t =
      avg b (fun j => (P.glow b j * Q.glow b j * phase b j t).re) := by
  have hh := congrArg Complex.re (P.glow_trace (b:=b) Q false t)
  simpa only [re_mean,rev,Bool.false_eq_true,↓reduceIte,Complex.ofReal_re] using hh.symm


variable (u : ℕ → ℂ)

theorem skew0 (t : ℤ) (b : ℕ) [NeZero b] :
    4*(three u).weighted (four u) b t = 3*(four u).weighted (three u) b t := by
  rw [weight_avg,weight_avg,←avg_scale,←avg_scale]
  apply congrArg (avg b)
  funext j
  rw [←Complex.re_ofReal_mul,←Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp only [four,three,two,mark_joint,glow_joint]
  push_cast
  ring

theorem skew1 (t : ℤ) (b : ℕ) [NeZero b] :
    4*(rightThree u).weighted (four u) b t =
      2*(four u).weighted (rightThree u) b t +
      4*(backward u).weighted ((four u).joint (two u)) b t := by
  rw [weight_avg,weight_avg,weight_avg,←avg_scale,←avg_scale,←avg_scale,←avg_add]
  apply congrArg (avg b)
  funext j
  rw [←Complex.re_ofReal_mul,←Complex.re_ofReal_mul,←Complex.re_ofReal_mul,←Complex.add_re]
  apply congrArg Complex.re
  simp only [rightThree,four,three,two,mark_joint,glow_joint]
  push_cast
  ring

theorem skew2 (t : ℤ) (b : ℕ) [NeZero b] :
    (backward u).weighted ((four u).joint (two u)) b t ≤
      19*(four u).charge (rightThree u) b false t := by
  refine (weighted_le _ _ _ _).trans_eq ?_
  rw [glow_avg,glow_avg,show (backward u).len=19 from rfl,Nat.cast_ofNat]
  refine congrArg ((19:ℝ) * ·) ?_
  apply congrArg (avg b)
  funext j
  apply congrArg Complex.re
  simp only [rightThree,glow_joint]
  ring

def bank (u : ℕ → ℂ) := Real.sqrt (excess u * evenMass u ^3)
theorem bank_nn : 0 ≤ bank u := Real.sqrt_nonneg _

theorem charge10 (hb : 101 ≤ b) (ho : Odd b) (ht : Odd t) (hx : |t| ≤ 3) :
    (four u).charge (three u) b false t ≤ (720/1000)*bank u := by
  have h : ∀ ij ∈ (four u).link (three u) b false t, above 49 ij.1 ij.2 = true :=
    meet (P:=four u) (Q:=three u) (L:=49) hb ht hx (by exact (by decide : 0<49))
  have h1 := bias_lb _ _ _ _ h
  have h2 := bias_ub (four u) (three u) b t
  have he := buy (r:=6400) (a:=1) (g:=0) (f:=true) (cond:=above 49) ho
    (by exact (show 76 < b by omega)) (by exact (show 57 < b by omega))
    (fourCode u) (threeCode u) (by decide) (by decide) rate10
    (t:=t) (Subset.refl _) h
  rw [paid_all,three_flux,paid_extra] at he
  have hn := bank_nn u
  unfold bank at *
  have ht := skew0 u t b
  push_cast at h1 he
  linarith only [h1,h2,he,ht,hn]

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape

variable {b : ℕ} [NeZero b] {t : ℤ} (u : ℕ → ℂ)
theorem right_flux : (rightThree u).flux = evenMass u ^3 := by
  rw [rightThree,flux_joint,two_flux,backward_flux,←pow_succ]

theorem left_flux : (leftThree u).flux = evenMass u ^3 := by
  rw [leftThree,flux_joint,revTwo_flux,forward_flux,←pow_succ]

theorem charge11 (hb : 101 ≤ b) (ho : Odd b) (ht : Odd t) (hx : |t| ≤ 3) :
    (four u).charge (rightThree u) b false t ≤ (450/1000)*bank u := by
  have h : ∀ ij ∈ (four u).link (rightThree u) b false t, above 68 ij.1 ij.2 = true :=
    meet (P:=four u) (Q:=rightThree u) (L:=49) hb ht hx (by exact (by decide : 19<49))
  have h1 := bias_lb _ _ _ _ h
  have h2 := bias_ub (four u) (rightThree u) b t
  have he := buy (r:=6000) (a:=1) (g:=0) (f:=true) (cond:=above 68) ho
    (by exact (show 76 < b by omega)) (by exact (show 57 < b by omega))
    (fourCode u) (rightCode u) (by decide) (by decide) rate11
    (t:=t) (Subset.refl _) h
  rw [paid_all,right_flux,paid_extra] at he
  have hn := bank_nn u
  unfold bank at *
  have hs := skew1 u t b
  have hr := skew2 u t b
  push_cast at h1 he
  linarith only [h1,h2,he,hs,hr,hn]

theorem charge12 (hb : 101 ≤ b) (ho : Odd b) (ht : Odd t) (hx : |t| ≤ 3) :
    (four u).charge (leftThree u) b false t ≤ (210/1000)*bank u := by
  have h : ∀ ij ∈ (four u).link (leftThree u) b false t, above 87 ij.1 ij.2 = true :=
    meet (P:=four u) (Q:=leftThree u) (L:=49) hb ht hx (by exact (by decide : 38<49))
  have he := charge_buy (r:=210) (a:=1) (g:=0) (cond:=above 87) ho
    (by exact (show 76 < b by omega)) (by exact (show 57 < b by omega))
    (fourCode u) (leftCode u) (by decide) (by decide) rate12 h
  rw [paid_all,left_flux,paid_extra,Nat.cast_ofNat] at he
  exact he

theorem pay_rev_lead :
    Real.sqrt (reserved (four u) (coefA 0)*reserved (revThree u) (coefA 2)) ≤ bank u := by
  rw [paid_all,four_flux,bank]
  apply Real.sqrt_le_sqrt
  have he := mul_le_mul_of_nonneg_right (paid_lead u) (pow_nonneg (even_nn u) 3)
  convert he using 1
  ring

theorem split_charge (P Q : Tape) (pl : P.len = 76) (ql : Q.len = 57)
    (hpo : P.off=0) (hqo : Q.off=57) (pa : Codes P 4 H4) (qa : Codes Q 3 R3)
    (hb : 101 ≤ b) (ho : Odd b) (ht : Odd t) (hx : |t| ≤ 3) :
    P.charge Q b false t ≤ 170/1000*Real.sqrt (reserved P (coefA 1)*reserved Q (coefA 0)) +
      50/1000*Real.sqrt (reserved P (coefA 0)*reserved Q (coefA 2)) := by
  have hx1 : approved H4 R3 P.len Q.len 4 3 170 1 0 false (above 106) = true := by rw [pl,ql];exact rate13
  have hx2 : approved H4 R3 P.len Q.len 4 3 50 0 2 false (below 8) = true := by rw [pl,ql];exact rate14
  let T := P.link Q b false t
  let A := T.filter fun r => 106 ≤ r.1+r.2
  let B := T.filter fun r => ¬106 ≤ r.1+r.2
  have ha : ∀ r ∈ A, above 106 r.1 r.2 = true := fun r hr => by simp only [A,mem_filter] at hr; exact decide_eq_true hr.2
  have hn : ∀ r ∈ B, below 8 r.1 r.2 = true := by
    intro r hr
    simp only [B,mem_filter] at hr
    obtain ⟨h1,h2⟩ := hr
    have hh := collision (ij:=r) (P:=P) (Q:=Q) (L:=49) (b:=b) (t:=t) hb ht hx h1
    exact decide_eq_true (by omega)
  have hp : P.len < b := by omega
  have hq : Q.len < b := by omega
  have h1 := buy ho hp hq pa qa (by decide) (by decide)
    (r:=170) (a:=1) (g:=0) (f:=false) (cond:=above 106) (t:=t) hx1
    (T:=A) (show A ⊆ T from filter_subset _ _) ha
  have h2 := buy ho hp hq pa qa (by decide) (by decide)
    (r:=50) (a:=0) (g:=2) (f:=false) (cond:=below 8) (t:=t) hx2
    (T:=B) (show B ⊆ T from filter_subset _ _) hn
  simpa only [ampl,Bool.false_eq_true,↓reduceIte,Nat.cast_one,one_mul,A,B,
    sum_filter_add_sum_filter_not,Nat.cast_ofNat,charge] using add_le_add h1 h2

theorem charge13 (hb : 101 ≤ b) (ho : Odd b) (ht : Odd t) (hx : |t| ≤ 3) :
    (four u).charge (revThree u) b false t ≤ (220/1000)*bank u := by
  have he := split_charge _ _ rfl rfl rfl rfl (fourCode u) (rev3Code u) hb ho ht hx
  rw [paid_extra,paid_all,revThree_flux] at he
  have hl := pay_rev_lead u
  unfold bank at *
  linarith only [he,hl]

theorem seventh_sym (z : ℂ) :
    let F := z^4*z^3+7*(z^4*(z^2*conj z))+21*(z^4*(conj z*conj z*z))+
        35*(z^4*(conj z*conj z*conj z))
    ((1/128:ℝ):ℂ) * (F+conj F) = (↑(z.re^7):ℂ) := by
  have he : (z.re:ℂ) = (z+conj z)/2 := by rw [Complex.add_conj];push_cast;ring
  simp only [map_add,map_mul,map_pow,map_ofNat,starRingEnd_self_apply]
  push_cast
  rw [he]
  ring

theorem peak1 (hb : 101 ≤ b) (ho : Odd b) :
    Window b 1 (fun j => (↑((evenEval b u j).re^7):ℂ)) (1/4 * bank u) := by
  have ho1 : Odd 1 := ⟨0,rfl⟩
  have h0 := Window.for_pair (four u) (three u) ho1 (b:=b) (fun t => charge10 (t:=t) u hb ho)
  have h1 := Window.for_pair (four u) (rightThree u) ho1 (b:=b) (fun t => charge11 (t:=t) u hb ho)
  have h2 := Window.for_pair (four u) (leftThree u) ho1 (b:=b) (fun t => charge12 (t:=t) u hb ho)
  have h3 := Window.for_pair (four u) (revThree u) ho1 (b:=b) (fun t => charge13 (t:=t) u hb ho)
  have hh := ((h0.plus (h1.times 7 (by norm_num))).plus (h2.times 21 (by norm_num))).plus
    (h3.times 35 (by norm_num))
  refine (symm_power (G:=fun j => (evenEval b u j).re^7) hh (A:=1/128)
    (by norm_num) ?_).change (fun _ => rfl) (by linarith only [bank_nn u])
  intro j
  simp only [four_plot,three_plot,rightThree,leftThree,revThree,revTwo,plot_joint,
    two_plot,forward_plot,backward_plot,Complex.ofReal_ofNat]
  exact seventh_sym _

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Real

def loose (X Y : ℝ) (m n : ℕ) (k : ℝ) :=
  (475/1000*√Y)^n * (k * √(X^m))

theorem odd_loose {X Y r s k : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (m n : ℕ) (h : (56*(475/1000:ℝ)^n*k)^2 * (X^m*Y^n) ≤ 4*(r*s)) :
    56*loose X Y m n k ≤ r+s := by
  have he : (56*loose X Y m n k)^2 ≤ (r+s)^2 := by
    rw [loose,show 56*((475/1000*√Y)^n*(k*√(X^m))) =
      (56*(475/1000:ℝ)^n*k) * (√(X^m)*(√Y)^n) by rw [mul_pow];ring,
      mul_pow (_*_*_),mul_pow (√(X^m)),Real.sq_sqrt (pow_nonneg hx m),←pow_mul (√Y),
      Nat.mul_comm n,pow_mul (√Y),Real.sq_sqrt hy]
    exact h.trans (by nlinarith only [sq_nonneg (r-s)])
  exact le_of_sq_le_sq he (by positivity)

theorem odd_three {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    56*loose X Y 5 3 (725/10000) ≤ 1/20*(X^3*Y) + 5/4*(X^2*Y^2) := by
  apply odd_loose hx hy (by positivity) (by positivity)
  linarith only [show 0 ≤ X^5*Y^3 by positivity]

theorem odd_five {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    56*loose X Y 3 5 (1/100) ≤ 1/10*(X^2*Y^2) + 1/10*(X*Y^3) := by
  apply odd_loose hx hy (by positivity) (by positivity)
  linarith only [show 0 ≤ X^3*Y^5 by positivity]

theorem odd_first {S X Y : ℝ} (hs : 0 ≤ S) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    8*(475/1000*√Y*(1/4*√(S*X^3))) ≤ S + 1/4*(X^3*Y) := by
  have he : (√(S*X^3)*√Y)^2 = S*(X^3*Y) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hy,mul_assoc]
  have hl : √(S*X^3)*√Y ≤ S + 1/4*(X^3*Y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    nlinarith only [sq_nonneg (S-1/4*(X^3*Y))]
  linarith only [hl,show 0 ≤ √(S*X^3)*√Y by positivity]


def tally (Y : ℝ) := (475/1000:ℝ)^2*Y

theorem tally_nn {Y : ℝ} (hy : 0 ≤ Y) : 0 ≤ tally Y := by unfold tally;positivity

theorem balance {S X Y u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ : ℝ}
    (hs : 0 ≤ S) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h0 : u₀ + S ≤ X^4)
    (h1 : u₁ ≤ 475/1000*√Y*(1/4*√(S*X^3)))
    (h2 : u₂ ≤ 13/100*(X^3*Y))
    (h3 : u₃ ≤ loose X Y 5 3 (725/10000))
    (h4 : u₄ ≤ tally Y^2 * X^2)
    (h5 : u₅ ≤ loose X Y 3 5 (1/100))
    (h6 : u₆ ≤ tally Y^3 * X)
    (h7 : u₇ ≤ 0)
    (h8 : u₈ ≤ tally Y^4) :
    u₀ + 8*u₁ + 28*u₂ + 56*u₃ + 70*u₄ + 56*u₅ + 28*u₆ + 8*u₇ + u₈ ≤ (X+Y)^4 := by
  have h₁ := (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤8)).trans (odd_first hs hx hy)
  have h₃ := (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤56)).trans (odd_three hx hy)
  have h₅ := (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ)≤56)).trans (odd_five hx hy)
  unfold tally at h4 h6 h8
  linarith only [h0,h₁,h2,h₃,h4,h₅,h6,h7,h8,show 0 ≤ X^3*Y by positivity,
    show 0 ≤ X^2*Y^2 by positivity,show 0 ≤ X*Y^3 by positivity,show 0 ≤ Y^4 by positivity]

theorem d_nn (a d : ℂ) : 0 ≤ dMass a d := by unfold dMass; positivity

theorem d_pow (b : ℕ) (a d : ℂ) (j n : ℕ) :
    dEval b a d j ^ (2*n) ≤ tally (dMass a d) ^ n := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (d_abs b a d j) 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (d_nn a d)] at hh

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Real
variable {b : ℕ} [NeZero b] (u : ℕ → ℂ) (a d : ℂ)

theorem re_squared (z : ℂ) : z.re^2 ≤ ‖z‖^2 :=
  (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _))

theorem even_share {p q : ℕ} (j : ℕ) :
    (evenEval b u j).re^(2*p)*dEval b a d j ^(2*q) ≤
    tally (dMass a d)^q * ‖evenEval b u j ^p‖^2 := by
  rw [mul_comm,norm_pow,←pow_mul,Nat.mul_comm p 2,pow_mul,pow_mul]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (tally_nn (d_nn a d)) _)
  · simpa only [pow_mul] using d_pow b a d j q
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (re_squared _) p

theorem even_four (hb : 101 ≤ b) (ho : Odd b) :
    avg b (fun j => (evenEval b u j).re^4 * dEval b a d j ^4) ≤
      tally (dMass a d)^2 * evenMass u^2 := by
  have he := two_pay (two u) ho (by exact (show 38 < b by omega)) (two_small u)
  simp only [two_plot,two_flux] at he
  refine (avg_mono (even_share (p:=2) (q:=2) (b:=b) u a d)).trans ?_
  rw [avg_scale]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem even_six (hb : 101 ≤ b) (ho : Odd b) :
    avg b (fun j => (evenEval b u j).re^2 * dEval b a d j ^6) ≤
      tally (dMass a d)^3 * evenMass u := by
  have he := two_pay (forward u) ho (by exact (show 19 < b by omega)) (f_small u)
  simp only [forward_plot,forward_flux] at he
  refine (avg_mono (even_share (p:=1) (q:=3) (b:=b) u a d)).trans ?_
  simp only [avg_scale,pow_one]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg (tally_nn (d_nn a d)) _)

theorem even_eight :
    avg b (fun j => dEval b a d j ^8) ≤ tally (dMass a d)^4 := by
  refine (avg_mono (fun j => d_pow b a d j 4)).trans_eq ?_
  exact avg_one _

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b]

theorem eighth_sum (b : ℕ) (F G : ℕ → ℝ) :
    avg b (fun j => (F j + G j)^8) =
    avg b (fun j => F j^8) + 8*avg b (fun j => F j^7*G j) +
      28*avg b (fun j => F j^6*G j^2) + 56*avg b (fun j => F j^5*G j^3) +
      70*avg b (fun j => F j^4*G j^4) + 56*avg b (fun j => F j^3*G j^5) +
      28*avg b (fun j => F j^2*G j^6) + 8*avg b (fun j => F j*G j^7) +
      avg b (fun j => G j^8) := by
  simp only [←avg_scale,←avg_add]
  apply congrArg (avg b)
  funext j
  ring

theorem eighth_aux (ho : Odd b) (hb : 101 ≤ b) (u : ℕ → ℂ) (a d : ℂ) :
    avg b (fun j => ((evenEval b u j).re + dEval b a d j)^8) ≤
      (evenMass u + dMass a d)^4 := by
  rw [eighth_sum b (fun j => (evenEval b u j).re) (dEval b a d)]
  have h1 := Window.real (A:=fun j => (evenEval b u j).re^7) (peak1 u hb ho) a d
  simp only [pow_one] at h1
  exact balance (excess_nn u) (even_nn u) (d_nn a d) (main_pay u ho hb) h1
    (second_pay ho hb u a d)
    (Window.real (A:=fun j => (evenEval b u j).re^5) (peak3 u hb ho) a d)
    (even_four u a d hb ho)
    (Window.real (A:=fun j => (evenEval b u j).re^3) (peak5 u hb ho) a d)
    (even_six u a d hb ho) (edge7 u hb a d) (even_eight a d)

theorem eighth_ok (ho : Odd b) (hb : 101 ≤ b) : eighth b := by
  intro u a d
  have hp : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
  exact (inv_mul_le_iff₀ hp).mp (eighth_aux ho hb u a d)

theorem all_sharp : sharp := by
  intro b hzero hb _ ho
  exact to_hls hb ho (eighth_ok ho hb)

end
end DigitCover.Quartic
