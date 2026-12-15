import Conjectures.Goldbach.PcDigitDiffProjection.Close

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Ribbon.Rig

def phase (b j : ℕ) (k : ℤ) := e ((j:ℝ)*k/b)

theorem phase_add (b j : ℕ) (x y : ℤ) :
    phase b j (x+y) = phase b j x * phase b j y := by
  rw [phase,phase,phase,←e_add']
  congr 1
  push_cast
  ring

theorem phase_neg (b j : ℕ) (x : ℤ) : phase b j (-x) = conj (phase b j x) := by
  simp [phase,e_conj',neg_div]

theorem phase_norm (b j : ℕ) (x : ℤ) : ‖phase b j x‖=1 := e_norm' _

def wt (k : ℕ) : ℝ := (coeff k:ℝ)/10000000000
theorem wt_nn (k : ℕ) : 0 ≤ wt k := by unfold wt; positivity
theorem wt_zero : wt 0=1 := by
  have he : coeff 0 = 10000000000 := by decide +kernel
  rw [wt,he]
  norm_num

def evenEval (b : ℕ) (u : ℕ → ℂ) (j : ℕ) :=
  ∑ k ∈ range 20, (wt k:ℂ)*u k*phase b j (2*k)

def evenMass (u : ℕ → ℂ) := ∑ k ∈ range 20, wt k * ‖u k‖^2

def dEval (b : ℕ) (a d : ℂ) (j : ℕ) : ℝ :=
  2 * ((a * phase b j 1).re + (d * phase b j 3).re)
def dMass (a d : ℂ) := 32*‖a‖^2 + 40*‖d‖^2

def eighth (b : ℕ) := ∀ (u : ℕ → ℂ) (a d : ℂ),
  (∑ j ∈ range b, ((evenEval b u j).re + dEval b a d j)^8) ≤
  (b:ℝ)*(evenMass u+dMass a d)^4

variable {b : ℕ} [NeZero b]

def half (b : ℕ) := (b+1)/2

theorem tariff_pair (hb : 101 ≤ b) (ho : Odd b) (f : ZMod b → ℝ)
    (hf : ∀ x, f (-x) = f x) :
    (∑ t, tariffW t*f t) =
    (∑ k ∈ range 20, wt k * f (↑(2*k:ℕ))) + (1/8)*f 1 + (1/10)*f 3 := by
  have hodd : b=2*(b/2)+1 := by obtain ⟨a,ha⟩ := ho; omega
  have he (x : ℕ) (hx : x ≤ b/2) :
      tariffW (x:ZMod b) = (Ribbon.weight x:ℝ)/20000000000 := by
    rw [tariffW,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]
  have hh (x : ℕ) (hx : x ∈ range (b/2)) :
      tariffW ((b/2+1+x:ℕ):ZMod b)*f (↑(b/2+1+x:ℕ)) =
      tariffW ((b/2-x:ℕ):ZMod b)*f (↑(b/2-x:ℕ)) := by
    rw [mem_range] at hx
    have ht : ((b/2+1+x:ℕ):ZMod b) = -((b/2-x:ℕ):ZMod b) := by
      rw [eq_neg_iff_add_eq_zero,←Nat.cast_add,show b/2+1+x+(b/2-x)=b by omega,ZMod.natCast_self]
    rw [he (b/2-x) (by omega)]
    unfold tariffW
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),min_eq_right (by omega),
      show b-(b/2+1+x)=b/2-x by omega,ht,hf]


  let z : ℕ → ℝ := fun k => tariffW (k:ZMod b) * f k
  let g : ℕ → ℝ := fun k => ((Ribbon.weight k:ℝ)/(if k=0 then 20000000000 else 10000000000))*f k
  have ht : ∑ t, tariffW t*f t = ∑ i ∈ range (b/2+1), g i := by
    rw [cyclic_sum]
    change ∑ i ∈ range b, z i = _
    conv_lhs => arg 1; rw [show b=b/2+1+b/2 by omega]
    rw [sum_range_add,sum_congr rfl hh]
    have hrev : (∑ i ∈ range (b/2), z (b/2-i)) = ∑ i ∈ range (b/2), z (i+1) := by
      rw [← sum_range_reflect (fun i => z (i+1)) (b/2)]
      refine sum_congr rfl fun i hi => congrArg z ?_
      rw [mem_range] at hi
      omega
    change (∑ i ∈ range (b/2+1), z i) + (∑ i ∈ range (b/2), z (b/2-i)) = _
    rw [hrev,sum_range_succ',sum_range_succ' (f:=g),add_right_comm,←sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [g,z,he _ (show i+1≤b/2 by omega),Nat.succ_ne_zero,↓reduceIte]
      ring
    simp only [z,g,he 0 (Nat.zero_le _),↓reduceIte]

  rw [ht,parity_sum,add_assoc _ ((1/8)*_)]
  congr 1
  · have hv (i : ℕ) : g (2*i) = wt i * f (↑(2*i:ℕ)) := by
      by_cases hi : i=0
      · subst i
        simp [g,Ribbon.weight,wt_zero]
      simp only [g,Ribbon.weight,show 2*i≠0 by omega,show 2*i≠1 by omega,
        show 2*i≠3 by omega,Nat.mul_mod_right,↓reduceIte,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),wt]
    simp_rw [hv]
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro i hi hn
    rw [mem_range] at hn
    rw [wt,coeff,part,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt
      ((show 0x129c07890013602d37001438439b001527ac9b0016329f9400175e70c00018b1f7a5001a3625d3001bf6eaf8001e04998a0020762a6000236d16d200271c4817002bd56efa0032257716003b15548c0048fc3b440061504f0500aa4c8a4902540be400 < 2^800 by decide +kernel).trans_le
        (Nat.pow_le_pow_right (by decide : 0<2) (show 800 ≤ 40*i by omega)))]
    simp
  have hu : (∑ i ∈ range ((b/2+1)/2), g (2*i+1)) = ∑ i ∈ range 2, g (2*i+1) := by
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ hi
    rw [mem_range] at hi
    simp [g,show i≠0 by omega,Ribbon.weight,show 2*i+1≠1 by omega,show 2*i+1≠3 by omega,
      show (2*i+1) % 2≠0 by omega]
  rw [hu,sum_range_succ,sum_range_one]
  norm_num [g,Ribbon.weight]

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {M : Type} [AddCommMonoid M] {n m b : ℕ}

abbrev band (n : ℕ) := range (n+1)

def row (n m k : ℕ) := (band n ×ˢ band m).filter (fun a => a.1+a.2=k)

def enroll (n m : ℕ) (f : ℕ → ℕ → M) (k : ℕ) :=
  ∑ a ∈ row n m k, f a.1 a.2

theorem enroll_all (n m : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ band (n+m), enroll n m f k = ∑ i ∈ band n, ∑ j ∈ band m, f i j := by
  simp only [enroll,row,sum_filter]
  rw [sum_comm,sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [band,mem_range] at hi hj
  rw [sum_ite_eq,ite_eq_left]
  exact mem_range.mpr (by omega)

theorem enroll_function (n m : ℕ) (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ) :
    ∑ k ∈ band (n+m), enroll n m f k * g k =
    ∑ i ∈ band n, ∑ j ∈ band m, f i j * g (i+j) := by
  rw [←enroll_all n m (fun i j => f i j * g (i+j))]
  refine sum_congr rfl fun k _ => ?_
  rw [enroll,enroll,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

def mix {α : Type} [Semiring α] (n m : ℕ) (f g : ℕ → α) :=
  enroll n m (fun i j => f i*g j)

theorem mix_sum {α : Type} [Semiring α] (n m : ℕ) (f g : ℕ → α) :
    ∑ k ∈ band (n+m), mix n m f g k =
    (∑ i ∈ band n, f i)*(∑ j ∈ band m, g j) := by
  rw [mix,enroll_all,sum_mul]
  simp only [mul_sum]

def Pack (n : ℕ) (Z : ℕ → ℂ) (A W V : ℕ → ℝ) :=
  ∀ i ∈ band n, ‖Z i‖ ≤ A i ∧ 0 ≤ W i ∧ 0 ≤ V i ∧ A i ^2 ≤ W i * V i

structure Tape where
  len : ℕ
  off : ℕ
  z : ℕ → ℂ
  a : ℕ → ℝ
  w : ℕ → ℝ
  v : ℕ → ℝ
  ok : Pack len z a w v

namespace Tape

variable (P Q : Tape)
abbrev S := band P.len
def flux := ∑ k ∈ P.S, P.v k

theorem zn (k : ℕ) (hk : k ∈ P.S) : ‖P.z k‖ ≤ P.a k := (P.ok k hk).1
theorem an (k : ℕ) (hk : k ∈ P.S) : 0 ≤ P.a k := (norm_nonneg _).trans (P.zn k hk)
theorem wn (k : ℕ) (hk : k ∈ P.S) : 0 ≤ P.w k := (P.ok k hk).2.1
theorem vn (k : ℕ) (hk : k ∈ P.S) : 0 ≤ P.v k := (P.ok k hk).2.2.1
theorem pay (k : ℕ) (hk : k ∈ P.S) : P.a k ^2 ≤ P.w k * P.v k := (P.ok k hk).2.2.2
theorem fnn : 0 ≤ P.flux := sum_nonneg P.vn

end Tape


theorem cash.squared {a b x : ℝ} (h : cash a b x) (hx : 0 ≤ x) : x^2 ≤ a*b :=
  (pow_le_pow_left₀ hx h.2.2 2).trans_eq (Real.sq_sqrt (mul_nonneg h.1 h.2.1))

namespace Tape
variable (P Q : Tape)

theorem pack_mul :
    Pack (P.len+Q.len) (mix P.len Q.len P.z Q.z) (mix P.len Q.len P.a Q.a)
      (mix P.len Q.len P.w Q.w) (mix P.len Q.len P.v Q.v) := by
  intro k hk
  have hm (r : ℕ × ℕ) (hr : r ∈ row P.len Q.len k) : r.1 ∈ P.S ∧ r.2 ∈ Q.S :=
    mem_product.mp (mem_filter.mp hr).1
  have ht (r : ℕ × ℕ) (hr : r ∈ row P.len Q.len k) :
      cash (P.w r.1*Q.w r.2) (P.v r.1*Q.v r.2) (P.a r.1*Q.a r.2) := by
    obtain ⟨h₁,h₂⟩ := hm r hr
    refine cash.of_sq (mul_nonneg (P.wn _ h₁) (Q.wn _ h₂)) (mul_nonneg (P.vn _ h₁) (Q.vn _ h₂)) ?_
    rw [mul_pow,mul_mul_mul_comm (P.w _) (Q.w _)]
    exact mul_le_mul (P.pay _ h₁) (Q.pay _ h₂) (sq_nonneg _) (mul_nonneg (P.wn _ h₁) (P.vn _ h₁))
  have he := cash.sum _ ht
  have hl : ‖mix P.len Q.len P.z Q.z k‖ ≤ mix P.len Q.len P.a Q.a k := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
    obtain ⟨h₁,h₂⟩ := hm r hr
    rw [norm_mul]
    exact mul_le_mul (P.zn _ h₁) (Q.zn _ h₂) (norm_nonneg _) (P.an _ h₁)
  exact ⟨hl,he.1,he.2.1,he.squared ((norm_nonneg _).trans hl)⟩

def joint : Tape where
  len := P.len + Q.len
  off := P.off + Q.off
  z := mix P.len Q.len P.z Q.z
  a := mix P.len Q.len P.a Q.a
  w := mix P.len Q.len P.w Q.w
  v := mix P.len Q.len P.v Q.v
  ok := P.pack_mul Q

theorem flux_joint : (P.joint Q).flux = P.flux * Q.flux := mix_sum _ _ _ _

end Tape

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Real Ribbon.Rig
variable {b : ℕ} [NeZero b]

theorem χ_cast (j x : ℕ) : χ j (x:ZMod b) = phase b j x := by
  have hb := NeZero.pos b
  rw [χ,phase,Int.cast_natCast,ZMod.val_natCast,←Nat.mod_add_div x b]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.cast_add,Nat.cast_mul]
  rw [show (j:ℝ)*(↑(x % b)+b*↑(x/b))/b = j*↑(x % b)/b + ↑(j*(x/b):ℕ) by
    rw [Nat.cast_mul];field_simp,e_add',e_nat',mul_one]

theorem series_neg (f : ℕ → ℝ) (x : ZMod b) : series f (-x) = conj (series f x) := by
  have he (j : ℕ) : χ j (-x) = conj (χ j x) := by
    have h := χ_diff j x (-x)
    simpa [χ,e] using h.symm
  simp only [series,map_sum,map_mul,Complex.conj_ofReal,he]

def hymn (b : ℕ) [NeZero b] (f : ℕ → ℝ) (k : ℕ) :=
  conj (series f (↑(2*k:ℕ):ZMod b))
def hymnA (b : ℕ) [NeZero b] (f : ℕ → ℝ) := conj (series f (1:ZMod b))/16
def hymnD (b : ℕ) [NeZero b] (f : ℕ → ℝ) := conj (series f (3:ZMod b))/20


theorem mass_pair (hb : 101 ≤ b) (ho : Odd b) (f : ℕ → ℝ) :
    (∑ t : ZMod b, tariffW t * ‖series f t‖^2) =
      evenMass (hymn b f) + dMass (hymnA b f) (hymnD b f) := by
  rw [tariff_pair hb ho (fun t => ‖series f t‖^2) (fun x => by rw [series_neg,Complex.norm_conj])]
  simp only [evenMass,dMass,hymn,hymnA,hymnD,Complex.norm_conj,norm_div]
  norm_num
  ring

theorem play (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range b, f j * (conj (series f (k:ZMod b)) * phase b j k).re) =
    ‖series f (k:ZMod b)‖^2 := by
  conv_rhs =>
    rw [←Complex.ofReal_re (‖series f (k:ZMod b)‖^2),Complex.ofReal_pow,←Complex.conj_mul']
  generalize hh : conj (series f (k:ZMod b)) = z
  simp only [series,χ_cast,mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem play_even (f : ℕ → ℝ) :
    (∑ j ∈ range b, f j * (evenEval b (hymn b f) j).re) = evenMass (hymn b f) := by
  simp only [evenEval,Complex.re_sum,mul_sum,evenMass,hymn,Complex.norm_conj]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [←play f (2*k),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc (↑(wt k):ℂ),Complex.re_ofReal_mul,mul_left_comm]
  push_cast
  rfl

theorem play_odd (f : ℕ → ℝ) :
    (∑ j ∈ range b, f j * dEval b (hymnA b f) (hymnD b f) j) =
    dMass (hymnA b f) (hymnD b f) := by
  have h1 := play (b:=b) f 1
  have h3 := play (b:=b) f 3
  simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h3
  have he (z w : ℂ) (c : ℝ) : (z/(c:ℂ)*w).re = (z*w).re / c := by
    rw [div_mul_eq_mul_div,Complex.div_ofReal_re]
  unfold dEval dMass hymnA hymnD
  simp only [norm_div,Complex.norm_conj,show (16:ℂ) = ((16:ℝ):ℂ) by norm_num,
    show (20:ℂ) = ((20:ℝ):ℂ) by norm_num,he,mul_add,sum_add_distrib,
    Complex.norm_real,Real.norm_eq_abs]
  simp only [mul_left_comm _ (2:ℝ),←mul_sum,←mul_div_assoc,←sum_div,h1,h3]
  norm_num
  ring

theorem play_all (f : ℕ → ℝ) :
    (∑ j ∈ range b, f j *
      ((evenEval b (hymn b f) j).re + dEval b (hymnA b f) (hymnD b f) j)) =
    evenMass (hymn b f) + dMass (hymnA b f) (hymnD b f) := by
  simp only [mul_add,sum_add_distrib,play_even,play_odd]


theorem squeeze {S X W : ℝ} (hS : 0 ≤ S) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (h : S^8 ≤ X^8 * (W*S^4)) : S ≤ W^(1/4:ℝ)*X^2 := by
  rcases hS.eq_or_lt with e|hp
  · rw [←e]; positivity
  apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,one_div,←rpow_natCast (W^(_ : ℝ)),show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,
    rpow_inv_rpow hW (by norm_num)]
  apply le_of_mul_le_mul_right _ (pow_pos hp 4)
  convert h using 1 <;> ring

theorem octave_dual (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {S : ℝ} (hs : 0 ≤ S)
    (he : (∑ i ∈ range b, f i * g i) = S) (hp : ∑ i ∈ range b, (g i)^8 ≤ (b:ℝ)*S^4) :
    S ≤ (b:ℝ)^(1/4:ℝ)*(size rp b f)^2 := by
  have hc : rp.HolderConjugate ((8:ℕ):ℝ) := by
    rw [rp_index]
    exact conj_index (by decide : 0 < 7)
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (range b) (f:=f) (g:=fun j => |g j|) hc
    (fun i _ => hf i) (fun i _ => abs_nonneg _)
  have ha (x : ℝ) : |x|^((8:ℕ):ℝ) = x^8 := by
    rw [rpow_natCast,show 8=2*4 by rfl, pow_mul,sq_abs,pow_mul]
  simp only [one_div,ha] at hh
  have ht := le_trans he.ge ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_abs_self (g i)) (hf i)).trans hh)
  refine squeeze hs (size_nonneg _ _ _ hf) (Nat.cast_nonneg b) ?_
  refine (pow_le_pow_left₀ hs ht 8).trans ?_
  rw [mul_pow,←rpow_natCast (_ ^ (((8:ℕ):ℝ)⁻¹)),
    rpow_inv_rpow (sum_nonneg fun i _ => by positivity) (by norm_num)]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem to_hls (hb : 101 ≤ b) (ho : Odd b) (he : eighth b) : hls b := by
  intro f hf
  rw [mass_pair hb ho]
  refine octave_dual f _ hf ?_ (play_all f) (he _ _ _)
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (wt_nn _) (sq_nonneg _))
    (by unfold dMass; positivity)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig
variable {b : ℕ} [NeZero b]

def mean (b : ℕ) (f : ℕ → ℂ) := (b:ℂ)⁻¹ * ∑ j ∈ range b, f j
def avg (b : ℕ) (f : ℕ → ℝ) := (b:ℝ)⁻¹ * ∑ j ∈ range b, f j

theorem re_mean (b : ℕ) (f : ℕ → ℂ) : (mean b f).re = avg b (fun j => (f j).re) := by
  rw [mean,avg,←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]

theorem avg_add (b : ℕ) (f g : ℕ → ℝ) :
    avg b (fun j => f j + g j) = avg b f + avg b g := by
  simp only [avg,sum_add_distrib,mul_add]
theorem avg_scale (b : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg b (fun j => c*f j) = c*avg b f := by
  rw [avg,avg,←mul_sum,mul_left_comm]
theorem avg_one (x : ℝ) : avg b (fun _ => x) = x := by
  have := NeZero.pos b
  simp [avg,inv_mul_cancel_left₀,show (b:ℝ) ≠ 0 by positivity]

theorem avg_mono {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) : avg b f ≤ avg b g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

theorem mean_phase (k : ℤ) :
    mean b (fun j => phase b j k) = if (b:ℤ) ∣ k then 1 else 0 := by
  have hb := NeZero.pos b
  have hk (j : ℕ) : phase b j k = χ j (k:ZMod b) := by
    cases k with
    | ofNat n => simpa using (χ_cast (b:=b) j n).symm
    | negSucc n =>
      have he := χ_diff j ((n+1:ℕ):ZMod b) (-((n+1:ℕ):ZMod b))
      rw [add_neg_cancel,show χ j (0:ZMod b)=1 by simp [χ,e],mul_one] at he
      rw [show Int.negSucc n = -((↑(n+1:ℕ)):ℤ) from rfl,phase_neg,Int.cast_neg,Int.cast_natCast,
        ←he,χ_cast]
  let a := (k:ZMod b).val
  have ha : a<b := ZMod.val_lt _
  have hl : a=0 ↔ (b:ℤ) ∣ k := by
    unfold a
    rw [ZMod.val_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := dft_ortho hb (show 0 < b from hb) ha
  simp only [Nat.cast_zero,mul_zero,zero_div,neg_zero,show e 0=1 by simp [e],mul_one] at he
  unfold a at he hl
  simp only [mean,hk,χ,he,hl]
  split <;> simp [show (b:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hb.ne']


namespace Tape

variable (P Q : Tape)
def key (i : ℕ) := 2*((i:ℤ)-P.off)
def atPh (u : ℕ → ℂ) (b j : ℕ) := ∑ i ∈ P.S, u i * phase b j (P.key i)

def plot (b j : ℕ) := P.atPh P.z b j
def glow (b j : ℕ) := P.atPh (fun k => P.a k) b j
def mark (b j : ℕ) := P.atPh (fun k => (k:ℂ)*P.a k) b j

theorem key_joint (i j : ℕ) : (P.joint Q).key (i+j) = P.key i + Q.key j := by
  simp only [key,joint,Nat.cast_add]
  ring

theorem atPh_joint (b j : ℕ) (f g : ℕ → ℂ) :
    (P.joint Q).atPh (mix P.len Q.len f g) b j = P.atPh f b j * Q.atPh g b j := by
  unfold atPh
  rw [show (P.joint Q).S = band (P.len+Q.len) from rfl,mix,enroll_function]
  simp only [key_joint,phase_add,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem plot_joint (b j : ℕ) :
    (P.joint Q).plot b j = P.plot b j * Q.plot b j :=
  P.atPh_joint Q b j P.z Q.z

theorem glow_joint (b j : ℕ) :
    (P.joint Q).glow b j = P.glow b j * Q.glow b j := by
  have h : (fun k => ((P.joint Q).a k:ℂ)) =
      mix (α:=ℂ) P.len Q.len (fun i => P.a i) (fun i => Q.a i) := by
    funext k
    simp only [joint,mix,enroll,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [glow,h,atPh_joint]
  rfl

theorem mark_joint (b j : ℕ) :
    (P.joint Q).mark b j = P.mark b j * Q.glow b j + P.glow b j * Q.mark b j := by
  have h (k : ℕ) : (k:ℂ)*((P.joint Q).a k:ℂ) =
      mix P.len Q.len (fun i => (i:ℂ)*P.a i) (fun i => (Q.a i:ℂ)) k +
      mix P.len Q.len (fun i => (P.a i:ℂ)) (fun i => (i:ℂ)*Q.a i) k := by
    simp only [joint,mix,enroll,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [←(mem_filter.mp hr).2,Nat.cast_add]
    ring
  simp only [mark,glow]
  rw [←atPh_joint,←atPh_joint]
  simp only [atPh,h,add_mul,sum_add_distrib]

end Tape

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape
variable (u : ℕ → ℂ)

def forward : Tape where
  len := 19
  off := 0
  z i := (wt i:ℂ) * u i
  a i := wt i * ‖u i‖
  w i := wt i
  v i := wt i * ‖u i‖^2
  ok := by
    intro i hi
    have h := wt_nn i
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
    exact ⟨le_rfl,h,by positivity,by exact le_of_eq (by ring)⟩

def backward : Tape where
  len := 19
  off := 19
  z i := conj ((forward u).z (19-i))
  a i := (forward u).a (19-i)
  w i := (forward u).w (19-i)
  v i := (forward u).v (19-i)
  ok := by
    intro i hi
    simp only [Complex.norm_conj]
    exact (forward u).ok _ (mem_range.mpr (by simp [forward];omega))

def two := (forward u).joint (forward u)
def three := (two u).joint (forward u)
def four := (three u).joint (forward u)
def revTwo := (backward u).joint (backward u)
def revThree := (revTwo u).joint (backward u)
def mixed := (forward u).joint (backward u)
def rightThree := (two u).joint (backward u)
def leftThree := (revTwo u).joint (forward u)

theorem forward_plot (b j : ℕ) : (forward u).plot b j = evenEval b u j := by
  simp [forward,plot,atPh,Tape.key,S,band,evenEval]

theorem backward_key (i : ℕ) (hi : i ∈ band 19) :
    (backward u).key i = -((forward u).key (19-i)) := by
  rw [band,mem_range] at hi
  simp only [forward,backward,Tape.key]
  omega

theorem backward_plot (b j : ℕ) : (backward u).plot b j = conj (evenEval b u j) := by
  rw [←forward_plot,plot,plot,atPh,atPh,map_sum]
  change (∑ i ∈ range 20, _) = ∑ i ∈ range 20, _
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [backward_key _ _ hi,phase_neg,map_mul]
  rfl

theorem forward_flux : (forward u).flux = evenMass u := rfl
theorem backward_flux : (backward u).flux = evenMass u := by
  exact sum_range_reflect (fun i => wt i * ‖u i‖^2) 20

theorem even_nn : 0 ≤ evenMass u := (forward u).fnn

theorem two_flux : (two u).flux = evenMass u ^2 := by
  rw [two,flux_joint,forward_flux,sq]
theorem three_flux : (three u).flux = evenMass u ^3 := by
  rw [three,flux_joint,two_flux,forward_flux,←pow_succ]
theorem four_flux : (four u).flux = evenMass u ^4 := by
  rw [four,flux_joint,three_flux,forward_flux,←pow_succ]

theorem two_plot (b j : ℕ) : (two u).plot b j = evenEval b u j ^2 := by
  rw [two,plot_joint,forward_plot,sq]
theorem three_plot (b j : ℕ) : (three u).plot b j = evenEval b u j ^3 := by
  rw [three,plot_joint,two_plot,forward_plot,←pow_succ]
theorem four_plot (b j : ℕ) : (four u).plot b j = evenEval b u j ^4 := by
  rw [four,plot_joint,three_plot,forward_plot,←pow_succ]

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Beam
variable {n m : ℕ}

theorem spool_joint (n m : ℕ) (f g : ℕ → ℕ) :
    spool (n+m+1) (mix n m f g) = spool (n+1) f * spool (m+1) g := by
  simp only [spool_sum]
  have hh := enroll_all n m (fun i j => (base^i*f i)*(base^j*g j))
  rw [← sum_mul_sum] at hh
  rw [←hh]
  refine sum_congr rfl fun k _ => ?_
  rw [mix,enroll,enroll,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [← (mem_filter.mp hr).2,pow_add]
  ring

def money (r : ℕ) := 10000000000^r
def cap (r : ℕ) := (20*2^40)^r

def Codes (P : Tape) (r z : ℕ) :=
  ∃ h : ℕ → ℕ, spool (P.len+1) h = z ∧ (∑ i ∈ P.S, h i) ≤ cap r ∧
    ∀ i ∈ P.S, P.w i = (h i:ℝ)/money r

variable {P Q : Tape} {r s x y : ℕ}

theorem Codes.joint (hp : Codes P r x) (hq : Codes Q s y) :
    Codes (P.joint Q) (r+s) (x*y) := by
  obtain ⟨f,hf,he,hp⟩ := hp
  obtain ⟨g,hg,ha,hq⟩ := hq
  refine ⟨mix P.len Q.len f g,?_,?_,?_⟩
  · rw [←hf,←hg,←spool_joint]
    rfl
  · change ∑ i ∈ band (P.len+Q.len), _ ≤ _
    rw [mix_sum,cap,pow_add]
    exact Nat.mul_le_mul he ha
  intro k hk
  change mix P.len Q.len P.w Q.w k = _
  simp only [mix,enroll,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
  rw [hp _ hi,hq _ hj,div_mul_div_comm,Nat.cast_mul,money,money,money,pow_add,Nat.cast_mul]

theorem Codes.weight_eq (hp : Codes P r x) (hr : r ≤ 4) {i : ℕ} (hi : i ∈ P.S) :
    P.w i = (part 192 i x:ℝ) / money r := by
  obtain ⟨f,rfl,he,hp⟩ := hp
  have hn (t : ℕ) (ht : t < P.len+1) : f t < base := by
    exact lt_of_le_of_lt ((single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)).trans he)
      ((Nat.pow_le_pow_right (by decide : 0 < 20*2^40) hr).trans_lt (by decide +kernel))
  have hv := crop_spool (m:=P.len+1) (n:=1) (k:=i)
    (Nat.succ_le_of_lt (mem_range.mp hi)) hn
  rw [crop_part] at hv
  simp only [spool,add_zero,mul_zero] at hv
  rw [hp i hi]
  exact congrArg (fun a : ℕ => (a:ℝ) / money r) hv.symm


def baseF := spool 20 coeff
def baseB := spool 20 (fun i => coeff (19-i))

theorem cap_sum (g : ℕ → ℕ) : (∑ i ∈ band 19, coeff (g i)) ≤ cap 1 := by
  refine le_trans (sum_le_sum (g:=fun _ => 2^40)
    fun i _ => (part_lt 40 _ _).le) ?_
  simp [band,cap]

variable (u : ℕ → ℂ)

theorem fCode : Codes (forward u) 1 baseF :=
  ⟨coeff,rfl,cap_sum id,fun _ _ => rfl⟩

theorem bCode : Codes (backward u) 1 baseB :=
  ⟨fun i => coeff (19-i),rfl,cap_sum (fun i => 19-i),fun _ _ => rfl⟩

theorem twoCode : Codes (two u) 2 (baseF*baseF) := (fCode u).joint (fCode u)

theorem threeCode : Codes (three u) 3 (baseF*baseF*baseF) := (twoCode u).joint (fCode u)

theorem fourCode : Codes (four u) 4 (baseF*baseF*baseF*baseF) := (threeCode u).joint (fCode u)

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b]

def rev (neg : Bool) (x : ℂ) := if neg then conj x else x

def freqSign (neg : Bool) (x : ℤ) := if neg then -x else x

theorem rev_norm (neg : Bool) (x : ℂ) : ‖rev neg x‖=‖x‖ := by
  cases neg <;> simp [rev]

namespace Tape
variable (P Q : Tape)

theorem rev_atPh (neg : Bool) (b j : ℕ) (v : ℕ → ℂ) :
    rev neg (P.atPh v b j) =
      ∑ i ∈ P.S, rev neg (v i)*phase b j (freqSign neg (P.key i)) := by
  cases neg <;> simp [rev,atPh,map_sum,freqSign,phase_neg]

def link (b : ℕ) (neg : Bool) (t : ℤ) :=
  (P.S ×ˢ Q.S).filter fun r => (b:ℤ) ∣ P.key r.1 + freqSign neg (Q.key r.2) + t

theorem linked {b : ℕ} {neg : Bool} {t : ℤ} {r : ℕ × ℕ} (hr : r ∈ P.link Q b neg t) :
    r.1 ∈ P.S ∧ r.2 ∈ Q.S ∧ (b:ℤ) ∣ P.key r.1 + freqSign neg (Q.key r.2) + t := by
  simpa only [link,mem_filter,mem_product,and_assoc] using hr

theorem eval_trace (neg : Bool) (t : ℤ) (f g : ℕ → ℂ) :
    mean b (fun j => P.atPh f b j * rev neg (Q.atPh g b j) * phase b j t) =
    ∑ r ∈ P.link Q b neg t, f r.1 * rev neg (g r.2) := by
  have hu (j : ℕ) :
      P.atPh f b j * rev neg (Q.atPh g b j) * phase b j t =
      ∑ r ∈ P.S ×ˢ Q.S, f r.1 * rev neg (g r.2) *
        phase b j (P.key r.1 + freqSign neg (Q.key r.2) + t) := by
    rw [rev_atPh]
    simp only [atPh,sum_product,sum_mul,mul_sum,phase_add]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    ring
  simp only [mean,hu]
  rw [sum_comm,mul_sum,link,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [←mul_sum,mul_left_comm,←mean,mean_phase]
  split <;> simp

def charge (b : ℕ) (neg : Bool) (t : ℤ) :=
  ∑ r ∈ P.link Q b neg t, P.a r.1 * Q.a r.2

theorem charge_nn (b : ℕ) (neg : Bool) (t : ℤ) : 0 ≤ P.charge Q b neg t :=
  sum_nonneg fun r hr => mul_nonneg (P.an _ (P.linked Q hr).1) (Q.an _ (P.linked Q hr).2.1)

theorem trace_bound (neg : Bool) (t : ℤ) :
    ‖mean b (fun j => P.plot b j * rev neg (Q.plot b j) * phase b j t)‖ ≤
    P.charge Q b neg t := by
  unfold plot
  rw [eval_trace]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨hx,hy,_⟩ := P.linked Q hr
  rw [norm_mul,rev_norm]
  exact mul_le_mul (P.zn _ hx) (Q.zn _ hy) (norm_nonneg _) (P.an _ hx)

theorem glow_trace (neg : Bool) (t : ℤ) :
    mean b (fun j => P.glow b j * rev neg (Q.glow b j) * phase b j t) =
    (P.charge Q b neg t:ℂ) := by
  unfold glow
  rw [eval_trace,charge,Complex.ofReal_sum]
  simp [rev]

def weighted (b : ℕ) (t : ℤ) :=
  ∑ r ∈ P.link Q b false t, (r.1:ℝ) * (P.a r.1 * Q.a r.2)

theorem mark_trace (t : ℤ) :
    mean b (fun j => P.mark b j * Q.glow b j * phase b j t) =
    (P.weighted Q b t:ℂ) := by
  have h := P.eval_trace (b:=b) Q false t (fun i => (i:ℂ)*P.a i) (fun i => Q.a i)
  simpa only [rev,Bool.false_eq_true,↓reduceIte,mark,glow,weighted,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc] using h

end Tape

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

variable {b : ℕ} {k : ℤ}

theorem small_zero (h : (b:ℤ) ∣ k) (hl : -(b:ℤ) < k) (hu : k < b) : k=0 := by
  rcases lt_trichotomy k 0 with h₁|h₁|h₁
  · have := Int.le_of_dvd (by omega : 0 < -k) (dvd_neg.mpr h)
    omega
  · exact h₁
  have := Int.le_of_dvd h₁ h
  omega

theorem take_two (ho : Odd b) (hd : (b:ℤ) ∣ 2*k) : (b:ℤ) ∣ k := by
  obtain ⟨a,ha⟩ := ho
  have he : (b:ℤ) = 2*a+1 := by exact_mod_cast ha
  have ht : (b:ℤ) ∣ (b:ℤ)*k - a*(2*k) :=
    dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  rwa [show (b:ℤ)*k-a*(2*k)=k by rw [he];ring] at ht

namespace Tape

variable {P Q : Tape} {neg : Bool} {t : ℤ}

theorem len_lt {i : ℕ} (hi : i ∈ P.S) : i ≤ P.len := Nat.lt_succ_iff.mp (mem_range.mp hi)

theorem link_right (ho : Odd b) (hb : Q.len < b) :
    Set.InjOn Prod.fst (↑(P.link Q b neg t) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hh ⟨u,v⟩ hu (he : x=u)
  subst u
  obtain ⟨_,h₁,d₁⟩ := P.linked Q hh
  obtain ⟨_,h₂,d₂⟩ := P.linked Q hu
  have hy : y ≤ Q.len := len_lt h₁
  have hv : v ≤ Q.len := len_lt h₂
  have hd : (b:ℤ) ∣ 2*((y:ℤ)-v) := by
    cases neg
    · convert dvd_sub d₁ d₂ using 1
      simp only [key,freqSign,Bool.false_eq_true,↓reduceIte]
      ring
    convert dvd_sub d₂ d₁ using 1
    simp only [key,freqSign,↓reduceIte]
    ring
  have := small_zero (take_two ho hd) (by omega) (by omega)
  simp [show y=v by omega]

theorem link_left (ho : Odd b) (hb : P.len < b) :
    Set.InjOn Prod.snd (↑(P.link Q b neg t) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hh ⟨u,v⟩ hu (he : y=v)
  subst v
  obtain ⟨h₁,_,d₁⟩ := P.linked Q hh
  obtain ⟨h₂,_,d₂⟩ := P.linked Q hu
  have hx : x ≤ P.len := len_lt h₁
  have hv : u ≤ P.len := len_lt h₂
  have hd : (b:ℤ) ∣ 2*((x:ℤ)-u) := by
    convert dvd_sub d₁ d₂ using 1
    simp only [key]
    ring
  have := small_zero (take_two ho hd) (by omega) (by omega)
  simp [show x=u by omega]

end Tape


namespace Tape
variable {P Q : Tape} {neg : Bool} {t : ℤ} {T : Finset (ℕ × ℕ)}

theorem parts_le {ι : Type} (A : Finset ι) (g : ℕ × ℕ → ι) (h : Set.InjOn g ↑T)
    (hm : ∀ r ∈ T, g r ∈ A) (f : ι → ℝ) (hf : ∀ i ∈ A, 0 ≤ f i) :
    ∑ r ∈ T, f (g r) ≤ ∑ i ∈ A, f i := by
  classical
  rw [← sum_image h]
  exact sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr hm) (fun i hi _ => hf i hi)

theorem pairing (ho : Odd b) (hp : P.len < b) (hq : Q.len < b)
    (ht : T ⊆ P.link Q b neg t) (u v : ℕ → ℝ) (F : ℕ → ℕ → ℝ) {R : ℝ}
    (hu : ∀ i ∈ P.S, 0 ≤ u i) (hv : ∀ j ∈ Q.S, 0 ≤ v j) (hr : 0 ≤ R)
    (he : ∀ i j, (i,j) ∈ T → F i j ^2 * (P.w i * Q.w j) ≤ R^2 * (u i * v j)) :
    ∑ r ∈ T, F r.1 r.2 * (P.a r.1 * Q.a r.2) ≤
      R * Real.sqrt ((∑ i ∈ P.S, u i * P.v i) * (∑ j ∈ Q.S, v j * Q.v j)) := by
  have hl (r) (h : r ∈ T) := P.linked Q (ht h)
  let A := fun i => u i * P.v i
  let B := fun j => v j * Q.v j
  have hn (i) (hi : i ∈ P.S) : 0 ≤ A i := mul_nonneg (hu i hi) (P.vn _ hi)
  have hn' (j) (hj : j ∈ Q.S) : 0 ≤ B j := mul_nonneg (hv j hj) (Q.vn _ hj)
  have hh (r : ℕ × ℕ) (h : r ∈ T) :
      cash (R^2*A r.1) (B r.2) (F r.1 r.2 * (P.a r.1 * Q.a r.2)) := by
    obtain ⟨hi,hj,_⟩ := hl r h
    refine cash.of_sq (mul_nonneg (sq_nonneg _) (hn _ hi)) (hn' _ hj) ?_
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (P.pay _ hi) (Q.pay _ hj)
      (sq_nonneg _) (mul_nonneg (P.wn _ hi) (P.vn _ hi))) (sq_nonneg _)).trans ?_
    rw [mul_mul_mul_comm (P.w _) (P.v _),←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (he r.1 r.2 h) (mul_nonneg (P.vn _ hi) (Q.vn _ hj))).trans_eq ?_
    unfold A B
    ring
  have h1 := parts_le _ Prod.fst ((link_right (P:=P) (neg:=neg) (t:=t) ho hq).mono
    (fun _ h => ht h)) (fun r h => (hl r h).1) A hn
  have h2 := parts_le _ Prod.snd ((link_left (Q:=Q) (neg:=neg) (t:=t) ho hp).mono
    (fun _ h => ht h)) (fun r h => (hl r h).2.1) B hn'
  have hs := cash.sum T hh
  rw [←mul_sum] at hs
  have hm := (hs.raise (mul_le_mul_of_nonneg_left h1 (sq_nonneg R)) h2).2.2
  rwa [mul_assoc,Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hr] at hm

end Tape

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape
variable {P Q : Tape}

def H4 := baseF*baseF*baseF*baseF

def spot (k : ℕ) : ℕ := if k=0 ∨ 25≤k then 1 else 0
def payUnits (k : ℕ) := (7+spot k)*part 192 k H4
def freeUnits (k : ℕ) := 8*money 4 - payUnits k
def slack (k : ℕ) : ℝ := (freeUnits k:ℝ) / (8*money 4)
theorem slack_nn (k : ℕ) : 0 ≤ slack k := by unfold slack; positivity

def reserved (P : Tape) (g : ℕ → ℝ) := ∑ i ∈ P.S, g i * P.v i

theorem reserved_nn (P : Tape) {g : ℕ → ℝ} (h : ∀ i, 0 ≤ g i) : 0 ≤ reserved P g :=
  sum_nonneg fun i hi => mul_nonneg (h i) (P.vn i hi)
theorem reserved_all (P : Tape) : reserved P (fun _ => 1) = P.flux := by
  simp [reserved,flux]

theorem money_pos (n : ℕ) : 0 < (money n:ℝ) := by unfold money; positivity

theorem free_test : every (fun k => decide (payUnits k ≤ 8*money 4 ∧
    (49 ≤ k → 97*(8*money 4) ≤ 100*freeUnits k))) 77 = true := by decide +kernel

theorem free_ok (k : ℕ) (hk : k ≤ 76) :
    payUnits k ≤ 8*money 4 ∧ (49 ≤ k → 97*(8*money 4) ≤ 100*freeUnits k) := by
  exact of_decide_eq_true (every_get free_test k (by omega))

theorem slack_big (k : ℕ) (hk : k ≤ 76) (hl : 49 ≤ k) : 97/100 ≤ slack k := by
  have h := money_pos 4
  rw [slack,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (100:ℝ)]
  exact_mod_cast (free_ok k hk).2 hl

variable (u : ℕ → ℂ)

def excess := reserved (four u) slack
theorem excess_nn : 0 ≤ excess u := reserved_nn _ slack_nn

theorem slack_eq {k : ℕ} (hk : k ∈ (four u).S) :
    ((7+(spot k:ℝ))/8)*(four u).w k + slack k = 1 := by
  have hp := (free_ok k (show k ≤ 76 from len_lt hk)).1
  have hm := money_pos 4
  rw [(fourCode u).weight_eq le_rfl hk,slack,freeUnits,Nat.cast_sub hp,payUnits,H4]
  push_cast
  field_simp
  ring

theorem small_weights (n x : ℕ) (h : every (fun k => decide (part 192 k x ≤ money n)) P.S.card = true)
    (hp : Codes P n x) (hn : n ≤ 4) (i : ℕ) (hi : i ∈ P.S) :
    P.w i ≤ 1 := by
  have hh : i < P.S.card := by rw [S,band,card_range]; exact mem_range.mp hi
  rw [hp.weight_eq hn hi,div_le_iff₀ (money_pos n),one_mul]
  exact_mod_cast (show part 192 i x ≤ money n from of_decide_eq_true (every_get h i hh))

theorem f_small (i : ℕ) (hi : i ∈ (forward u).S) : (forward u).w i ≤ 1 := by
  refine small_weights _ _ ?_ (fCode u) (by decide) i hi
  change every _ 20 = true
  decide +kernel

theorem two_small (i : ℕ) (hi : i ∈ (two u).S) : (two u).w i ≤ 1 := by
  refine small_weights _ _ ?_ (twoCode u) (by decide) i hi
  change every _ 39 = true
  decide +kernel


theorem reserved_joint (P Q : Tape) (g : ℕ → ℝ) :
    reserved (P.joint Q) g =
      ∑ i ∈ P.S, ∑ j ∈ Q.S, g (i+j) * (P.v i * Q.v j) := by
  rw [←enroll_all P.len Q.len (fun i j => g (i+j)*(P.v i * Q.v j))]
  refine sum_congr rfl fun k _ => ?_
  change g k * mix P.len Q.len P.v Q.v k = _
  rw [mix,enroll,enroll,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [(mem_filter.mp hr).2]

def lead (k : ℕ) : ℝ := if 49≤k then 97/100 else 0
theorem lead_nn (k : ℕ) : 0 ≤ lead k := by unfold lead; split <;> norm_num

theorem revThree_flux : (revThree u).flux = evenMass u ^3 := by
  rw [revThree,revTwo,flux_joint,flux_joint,backward_flux]
  ring

theorem lead_back : reserved (revThree u) (fun i => lead (57-i)) =
    reserved (three u) lead := by
  unfold revThree revTwo three two
  have hex (P Q R : Tape) (g : ℕ → ℝ) :
      reserved ((P.joint Q).joint R) g = ∑ j ∈ R.S, ∑ i ∈ P.S,
        ∑ k ∈ Q.S, g (i+k+j) * (P.v i * Q.v k) * R.v j := by
    rw [reserved_joint,sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [←sum_mul]
    simp only [←mul_assoc]
    rw [←sum_mul]
    simpa only [reserved,←mul_assoc] using congrArg (· * R.v j) (reserved_joint P Q (fun i => g (i+j)))
  have hr (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ i ∈ range 20, ∑ j ∈ range 20, ∑ k ∈ range 20, g i j k) =
      ∑ i ∈ range 20, ∑ j ∈ range 20, ∑ k ∈ range 20, g (19-i) (19-j) (19-k) := by
    rw [←sum_range_reflect (fun i => ∑ j ∈ range 20, ∑ k ∈ range 20, g i j k)]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_range_reflect (fun j => ∑ k ∈ range 20, g (19-i) j k)]
    refine sum_congr rfl fun j _ => (sum_range_reflect _ _).symm
  rw [hex,hex]
  change (∑ j ∈ range 20, ∑ i ∈ range 20, ∑ k ∈ range 20, _) =
    ∑ j ∈ range 20, ∑ i ∈ range 20, ∑ k ∈ range 20, _
  conv_rhs => rw [hr]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  rw [mem_range] at hi hj hk
  rw [show 57-(i+k+j) = 19-i+(19-k)+(19-j) by omega]
  rfl

theorem lead_cost : reserved (revThree u) (fun i => lead (57-i)) * evenMass u ≤ excess u := by
  rw [lead_back,←forward_flux,excess,four,reserved_joint,reserved,flux,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ((three u).vn _ hi) ((forward u).vn _ hj))
  have h₁ : i ≤ 57 := len_lt hi
  have h₂ : j ≤ 19 := len_lt hj
  unfold lead
  split
  · exact slack_big _ (by omega) (by omega)
  exact slack_nn _

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Tape

variable {b : ℕ} [NeZero b] {P : Tape}

theorem diag_trace (P : Tape) (ho : Odd b) (hb : P.len < b) :
    avg b (fun j => ‖P.plot b j‖^2) = ∑ i ∈ P.S, ‖P.z i‖^2 := by
  have hh := P.eval_trace (b:=b) P true 0 P.z P.z
  have ht : P.link P b true 0 = P.S.diag := by
    ext r
    rcases r with ⟨x,y⟩
    constructor
    · intro hr
      obtain ⟨hi,hj,hd⟩ := P.linked P hr
      have he : (b:ℤ) ∣ 2*((x:ℤ)-y) := by
        convert hd using 1
        simp only [Tape.key,freqSign,↓reduceIte]
        ring
      have hx : x ≤ P.len := len_lt hi
      have hy : y ≤ P.len := len_lt hj
      have := small_zero (take_two ho he) (by omega) (by omega)
      simp [show x=y by omega,hj]
    intro hr
    simp at hr
    simp [link,hr,freqSign];omega
  rw [ht,sum_diag] at hh
  have h := congrArg Complex.re hh
  rw [re_mean,Complex.re_sum] at h
  simp only [rev,↓reduceIte,show ∀ j, phase b j 0 = 1 from by simp [phase,e],
    mul_one,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re] at h
  exact h

theorem two_pay (P : Tape) (ho : Odd b) (hb : P.len < b)
    (hw : ∀ i ∈ P.S, P.w i ≤ 1) :
    avg b (fun j => ‖P.plot b j‖^2) ≤ P.flux := by
  rw [diag_trace P ho hb]
  refine sum_le_sum fun i hi => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (P.zn _ hi) 2).trans
    ((P.pay _ hi).trans (mul_le_of_le_one_left (P.vn _ hi) (hw _ hi)))


variable (u : ℕ → ℂ)

theorem far_spot (P : Tape) (hd : P.len = 76) (hx : P.off = 0) (ho : Odd b) (hb : 101 ≤ b) {r : ℕ × ℕ}
    (hr : r ∈ P.link P b false 0) : spot r.1 = 1 ∧ spot r.2 = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := P.linked P hr
  have h₄ : (b:ℤ) ∣ 2*((r.1:ℤ)+r.2) := by
    convert h₃ using 1
    simp only [Tape.key,freqSign,Bool.false_eq_true,↓reduceIte,hx]
    ring
  have h : (b:ℤ) ∣ ((r.1:ℤ)+r.2) := take_two ho h₄
  have hi : r.1 ≤ P.len := len_lt h₁
  have hj : r.2 ≤ P.len := len_lt h₂
  have ht : r.1+r.2=0 ∨ b ≤ r.1+r.2 := by
    by_cases hn : r.1+r.2=0
    · exact Or.inl hn
    have := Int.le_of_dvd (by omega : 0 < (r.1:ℤ)+r.2) h
    omega
  unfold spot
  constructor <;> split_ifs <;> omega

theorem high_pairs (P : Tape) (hd : P.len = 76) (hx : P.off = 0) (ho : Odd b) (hb : 101 ≤ b) :
    P.charge P b false 0 ≤
      ∑ i ∈ P.S, (spot i:ℝ) * P.a i ^2 := by
  let T := P.link P b false 0
  let g (i : ℕ) := (spot i:ℝ) * P.a i^2
  have hm (r) (h : r ∈ T) := P.linked P h
  have hg (i) (_ : i ∈ P.S) : 0 ≤ g i := by unfold g; positivity
  have hp : P.len < b := by omega
  have h1 := parts_le P.S Prod.fst (T:=T) (link_right ho hp) (fun _ h => (hm _ h).1) g hg
  have h2 := parts_le P.S Prod.snd (T:=T) (link_left ho hp) (fun _ h => (hm _ h).2.1) g hg
  have ht (r) (hr : r ∈ T) : 2*(P.a r.1*P.a r.2) ≤ g r.1+g r.2 := by
    obtain ⟨h,h'⟩ := far_spot P hd hx ho hb hr
    simp only [g,h,h',Nat.cast_one,one_mul]
    nlinarith only [sq_nonneg (P.a r.1-P.a r.2)]
  have hh := sum_le_sum ht
  rw [←mul_sum,sum_add_distrib] at hh
  change (∑ r ∈ T, P.a r.1*P.a r.2) ≤ ∑ i ∈ P.S, g i
  linarith only [hh,h1,h2]


theorem oct_major (z : ℂ) : z.re^8 ≤ (7*‖z^4‖^2 + (z^4*z^4).re)/8 := by
  have he : 7*‖z^4‖^2 + (z^4*z^4).re =
      8*z.re^8 + 112*z.re^4*z.im^4 + 8*z.im^8 := by
    rw [norm_pow,←pow_mul,mul_comm 4 2,pow_mul,Complex.sq_norm,Complex.normSq_apply]
    simp only [show (4:ℕ)=2+2 from rfl,pow_add,pow_two,Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  linarith only [show 0 ≤ 112*z.re^4*z.im^4 by positivity,show 0 ≤ z.im^8 by positivity]

theorem hex_major (z : ℂ) : z.re^6 ≤ (5*‖z^3‖^2 + (z^3*z^3).re)/6 := by
  have he : 5*‖z^3‖^2 + (z^3*z^3).re =
      6*z.re^6 + 30*z.re^2*z.im^4 + 4*z.im^6 := by
    rw [norm_pow,←pow_mul,mul_comm 3 2,pow_mul,Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_succ,pow_zero,mul_one,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  linarith only [show 0 ≤ 30*z.re^2*z.im^4 by positivity,show 0 ≤ z.im^6 by positivity]


theorem spot_pay (k : ℕ) (hk : k ∈ (four u).S) :
    (7*‖(four u).z k‖^2 + (spot k:ℝ)*(four u).a k ^2)/8 +
       slack k * (four u).v k ≤ (four u).v k := by
  have he := congrArg (· * (four u).v k) (slack_eq u hk)
  have ha := pow_le_pow_left₀ (norm_nonneg _) ((four u).zn k hk) 2
  have hw := mul_le_mul_of_nonneg_left ((four u).pay k hk)
    (show (0:ℝ) ≤ 7+spot k by positivity)
  linarith only [he,ha,hw]

theorem main_pay (ho : Odd b) (hb : 101 ≤ b) :
    avg b (fun j => (evenEval b u j).re^8) + excess u ≤ evenMass u ^4 := by
  let P := four u
  have hp : P.len < b := show 76 < b by omega
  have h1 := diag_trace P ho hp
  have h2 : avg b (fun j => (P.plot b j * P.plot b j).re) ≤
      ∑ i ∈ P.S, (spot i:ℝ)*P.a i^2 := by
    rw [← re_mean b (fun j => P.plot b j * P.plot b j)]
    have he := P.trace_bound (b:=b) P false 0
    simp only [rev,Bool.false_eq_true,↓reduceIte,
      show ∀ j, phase b j 0 = 1 from by simp [phase,e],mul_one] at he
    exact (Complex.re_le_norm _).trans (he.trans (high_pairs P rfl rfl ho hb))
  have h3 (j) : (evenEval b u j).re^8 ≤
      (7*‖P.plot b j‖^2 + (P.plot b j * P.plot b j).re)/8 := by
    simpa only [P,four_plot] using oct_major (evenEval b u j)
  refine (add_le_add_left (avg_mono h3) _).trans ?_
  have hh := sum_le_sum (spot_pay u)
  rw [sum_add_distrib,←sum_div,sum_add_distrib,←mul_sum] at hh
  change (7* _ + _)/8 + excess u ≤ (four u).flux at hh
  rw [four_flux] at hh
  simp only [div_eq_inv_mul,avg_scale,avg_add,h1]
  change (7*(∑ i ∈ P.S, ‖P.z i‖^2) + _)/8 + _ ≤ _ at hh
  linarith only [hh,h2]

end

end DigitCover.Quartic
