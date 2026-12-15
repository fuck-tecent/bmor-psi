import Mathlib


/- Fourier identities adapted from PcParityFiberConditionalBound, ca3ecd258. -/
namespace DigitCover
noncomputable section
open Finset
open scoped ComplexConjugate
def e (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def ft (X : ℕ) (F : ℕ → ℂ) (j : ℕ) := ((X:ℂ)⁻¹)*∑ x ∈ Finset.range X, F x * e ((j:ℝ)*x/X)
def vals {h : ℕ} (b : ℕ) (r : Fin h → ℕ) := ∑ j, r j * b^j.val
theorem e_add' (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem e_norm' (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem e_nat' (i : ℕ) : e i = 1 := by
  unfold e
  push_cast
  rw [show (2:ℂ)*Real.pi*i*Complex.I = i*(2*Real.pi*Complex.I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I _
theorem e_conj' (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  rw [e,e,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
    mul_neg,Complex.ofReal_neg,neg_mul]

theorem dft_unit (r : ℝ) : e r = 1 ↔ ∃ n : ℤ, r = (n:ℝ) := by
  have hk : (2:ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : ((2*Real.pi*r:ℝ):ℂ)*Complex.I = (r:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  unfold e
  rw [Complex.exp_eq_one_iff,he]
  exact exists_congr fun n => by rw [mul_left_inj' hk, ←Complex.ofReal_intCast, Complex.ofReal_inj]

theorem dft_mul (X x y j : ℕ) :
    e ((j:ℝ)*y/X) * e (-((j:ℝ)*x/X)) = e (((y:ℝ)-x)/X)^j := by
  unfold e
  rw [← Complex.exp_add, ←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem dft_ortho {X x y : ℕ} (hX : 0<X) (hx : x<X) (hy : y<X) :
    (∑ j ∈ range X, e ((j:ℝ)*y/X) * e (-((j:ℝ)*x/X))) =
      if y=x then (X:ℂ) else 0 := by
  simp_rw [dft_mul]
  by_cases he : y=x
  · subst y
    simp [e]
  rw [ite_eq_right he]
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  let r := ((y:ℝ)-x)/X
  have hz : e r ≠ 1 := by
    intro hz
    obtain ⟨m,hm⟩ := (dft_unit r).mp hz
    have hm1 : -1 < (m:ℝ) := by
      rw [←hm]
      apply (lt_div_iff₀ hp).mpr
      linarith only [show (x:ℝ)<X by exact_mod_cast hx, Nat.cast_nonneg (α:=ℝ) y]
    have hm2 : (m:ℝ) < 1 := by
      rw [←hm]
      apply (div_lt_iff₀ hp).mpr
      linarith only [show (y:ℝ)<X by exact_mod_cast hy, Nat.cast_nonneg (α:=ℝ) x]
    have hml : -1 < m := by exact_mod_cast hm1
    have hmr : m < 1 := by exact_mod_cast hm2
    have hmz : m = 0 := by omega
    rw [hmz,Int.cast_zero] at hm
    exact he (by exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right hp.ne'))
  have hroot : e r ^ X = 1 := by
    have hpow : e r ^ X = e ((X:ℝ)*r) := by
      unfold e
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow,dft_unit]
    refine ⟨(y:ℤ)-x,?_⟩
    unfold r
    rw [mul_div_cancel₀ _ hp.ne']
    push_cast
    rfl
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
  rw [geom_sum_mul,hroot,sub_self]

theorem invFt {X x : ℕ} (hX : 0 < X) (hx : x < X) (F : ℕ → ℂ) :
    F x = ∑ j ∈ range X, ft X F j * e (-((j:ℝ)*x/X)) := by
  have hp : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  symm
  calc
    _ = (X:ℂ)⁻¹ * ∑ j ∈ range X, ∑ y ∈ range X,
          F y * (e ((j:ℝ)*y/X) * e (-((j:ℝ)*x/X))) := by
      simp only [ft,mul_assoc,Finset.sum_mul,Finset.mul_sum]
    _ = (X:ℂ)⁻¹ * ∑ y ∈ range X, F y * (if y=x then (X:ℂ) else 0) := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [←mul_sum,dft_ortho hX hx (mem_range.mp hy)]
    _ = F x := by
      simp only [mul_ite,mul_zero,sum_ite_eq',mem_range,ite_eq_left hx]
      field_simp

theorem dft_conj (r : ℝ) : conj (e (-r)) = e r := by
  unfold e
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp

theorem parsevalFt {X : ℕ} (hX : 0 < X) (F : ℕ → ℂ) :
    (∑ j ∈ range X, ‖ft X F j‖^2) = (X:ℝ)⁻¹ * ∑ x ∈ range X, ‖F x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_pow,← Complex.mul_conj']
  calc
    _ = (X:ℂ)⁻¹ * ∑ j ∈ range X, ∑ x ∈ range X,
          F x * conj (ft X F j * e (-((j:ℝ)*x/X))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      nth_rw 1 [ft]
      rw [mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl
      intro x _
      rw [map_mul,dft_conj]
      ring
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro x hx
      rw [← mul_sum,←map_sum,←invFt hX (mem_range.mp hx)]

theorem digit_lt {h b : ℕ} (r : Fin h → ℕ)
    (hr : ∀ j, r j < b) : vals b r < b^h := by
  induction h with
  | zero => simp [vals]
  | succ h ih =>
    have hu := ih (fun j => r j.castSucc) (fun j => hr _)
    have hv := Nat.mul_le_mul_right (b^h) (show r (Fin.last h)+1 ≤ b from hr _)
    unfold vals at hu ⊢
    change (∑ j : Fin h, r j.castSucc * b^j.val) < b^h at hu
    rw [Fin.sum_univ_castSucc,pow_succ']
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.add_mul,one_mul] at hv
    omega


end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

variable {α M : Type} {h b : ℕ}

abbrev initF (v : Fin (h + 1) → α) (i : Fin h) := v i.castSucc
abbrev lastF (v : Fin (h + 1) → α) := v (Fin.last h)
abbrev snocF (v : Fin h → α) (x : α) : Fin (h+1) → α :=
  Fin.snoc (α:=fun _ => α) v x

theorem peel [AddCommMonoid M] (s : Fin (h + 1) → Finset α)
    (f : (Fin (h+1) → α) → M) :
    ∑ x ∈ Fintype.piFinset s, f x =
      ∑ v ∈ Fintype.piFinset (initF s), ∑ a ∈ lastF s, f (snocF v a) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun r _ => snocF r.1 r.2)
    (fun x _ => (initF x,lastF x)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    obtain ⟨hv,ha⟩ := mem_product.mp hr
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [snocF,Fin.snoc_last] using ha
    · simpa only [snocF,Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hv j
  · intro x hx
    have := Fintype.mem_piFinset.mp hx
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => this j.castSucc,this _⟩
  · intro r _
    apply Prod.ext
    · funext j
      exact Fin.snoc_castSucc (α:=fun _ => α) r.2 r.1 j
    · exact Fin.snoc_last (α:=fun _ => α) r.2 r.1
  · exact fun x _ => Fin.snoc_init_self (α:=fun _ => α) x

theorem split_digits [AddCommMonoid M] (hb : 0 < b) (n : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (n*b), f i) = ∑ a ∈ range b, ∑ i ∈ range n, f (a + b*i) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun r _ => r.1 + b*r.2) (fun t _ => (Nat.mod t b, t/b))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    rw [mem_product,mem_range,mem_range] at hr
    have hh := Nat.mul_le_mul_left b (show r.2+1 ≤ n from hr.2)
    rw [Nat.mul_add, Nat.mul_one] at hh
    exact mem_range.mpr (by rw [Nat.mul_comm n]; omega)
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt i hb),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (mem_range.mp hi))⟩
  · rintro ⟨a,c⟩ hr
    have ha := mem_range.mp (mem_product.mp hr).1
    exact Prod.ext ((Nat.add_mul_mod_self_left a b c).trans (Nat.mod_eq_of_lt ha))
      ((Nat.add_mul_div_left a c hb).trans (by rw [Nat.div_eq_of_lt ha,zero_add]))
  · exact fun t _ => Nat.mod_add_div t b

def wave (b h : ℕ) (j : Fin h) (i : ℕ) (u : ℤ) :=
  e (-((i:ℝ) * (u:ℝ) * (b:ℝ)^j.val / (b:ℝ)^h))

theorem wave_lower (hb : 0 < b) (a i : ℕ) (j : Fin h) (u : ℤ) :
    wave b (h+1) j.castSucc (a+b*i) u =
      wave b (h+1) j.castSucc a u * wave b h j i u := by
  have hb' : (b:ℝ) ≠ 0 := by positivity
  unfold wave
  rw [← e_add']
  congr 1
  push_cast
  rw [Fin.val_castSucc,pow_succ]
  field_simp
  ring

def tone (b a : ℕ) (u : ℤ) := e (-((a:ℝ) * (u:ℝ) / b))

theorem wave_top (hb : 0 < b) (a i : ℕ) (u : ℤ) :
    wave b (h+1) (Fin.last h) (a+b*i) u = tone b a u := by
  have hb' : (b:ℝ) ≠ 0 := by positivity
  unfold wave tone
  rw [show -((↑(a+b*i):ℝ) * u * (b:ℝ)^(Fin.last h).val / (b:ℝ)^(h+1)) =
    -((a:ℝ)*u/b) + (↑(-((i:ℤ)*u)):ℝ) by
      push_cast
      rw [pow_succ]
      field_simp
      ring, e_add', (dft_unit _).mpr ⟨_, rfl⟩, mul_one]

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

structure Stage (α β : Type) where
  inputs : Finset α
  outputs : Finset β
  charge : α → ℤ
  coef : α → β → ℂ
  fee : α → ℝ

variable {α β ι : Type} {h b q : ℕ}

def sound (b q : ℕ) (s : Stage α β) :=
  (∀ x ∈ s.inputs, 0 ≤ s.fee x) ∧
  ∀ (ι : Type) (I : Finset ι) (F : α → ι → ℂ),
    (∑ i ∈ range b, (∑ k ∈ s.outputs, ∑ u ∈ I,
      ‖∑ x ∈ s.inputs, F x u * (tone b i (s.charge x) * s.coef x k)‖^2)^q) ≤
    ∑ x ∈ s.inputs, s.fee x * (∑ u ∈ I, ‖F x u‖^2)^q

abbrev src (s : Fin h → Stage α β) := Fintype.piFinset fun j => (s j).inputs
abbrev dest (s : Fin h → Stage α β) := Fintype.piFinset fun j => (s j).outputs
def fee (s : Fin h → Stage α β) (x : Fin h → α) := ∏ j, (s j).fee (x j)
def packet (b : ℕ) (s : Fin h → Stage α β) (i : ℕ)
    (x : Fin h → α) (k : Fin h → β) :=
  ∏ j, (wave b h j i ((s j).charge (x j)) * (s j).coef (x j) (k j))
def emit (b : ℕ) (s : Fin h → Stage α β) (F : (Fin h → α) → ℂ)
    (i : ℕ) (k : Fin h → β) :=
  ∑ x ∈ src s, F x * packet b s i x k
def carry (b : ℕ) (s : Fin (h+1) → Stage α β) (a : ℕ) (x : Fin h → α) :=
  ∏ j, wave b (h+1) j.castSucc a ((initF s j).charge (x j))
def nextF (b : ℕ) (s : Fin (h+1) → Stage α β)
    (F : (Fin (h+1) → α) → ι → ℂ) (a : ℕ) (x : Fin h → α) (ku : β × ι) :=
  (∑ u ∈ (lastF s).inputs, F (snocF x u) ku.2 *
    (tone b a ((lastF s).charge u) * (lastF s).coef u ku.1)) * carry b s a x

theorem carry_norm (b : ℕ) (s : Fin (h+1) → Stage α β) (a : ℕ) (x : Fin h → α) :
    ‖carry b s a x‖ = 1 := by
  simp [carry,norm_prod,wave,e_norm']

theorem packet_eq (hb : 0 < b) (s : Fin (h+1) → Stage α β) (a i : ℕ)
    (x : Fin h → α) (k : Fin h → β) (u : α) (c : β) :
    packet b s (a+b*i) (snocF x u) (snocF k c) =
      (tone b a ((lastF s).charge u) * (lastF s).coef u c) *
      carry b s a x * packet b (initF s) i x k := by
  rw [packet,Fin.prod_univ_castSucc]
  simp only [snocF,Fin.snoc_castSucc,Fin.snoc_last,wave_lower hb,wave_top hb]
  simp only [packet,carry,initF,lastF,mul_assoc,prod_mul_distrib]
  ring

theorem emit_eq (hb : 0 < b) (s : Fin (h+1) → Stage α β) (a i : ℕ)
    (F : (Fin (h+1) → α) → ι → ℂ) (k : Fin h → β) (c : β) (u : ι) :
    emit b s (fun y => F y u) (a+b*i) (snocF k c) =
    emit b (initF s) (fun x => nextF b s F a x (c,u)) i k := by
  rw [emit, src, peel, emit]
  apply sum_congr rfl
  intro x _
  rw [nextF,sum_mul,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [packet_eq hb]
  simp only [mul_assoc]

theorem fee_eq (s : Fin (h+1) → Stage α β) (x : Fin h → α) (u : α) :
    fee s (snocF x u) = fee (initF s) x * (lastF s).fee u := by
  simp only [fee,Fin.prod_univ_castSucc (n:=h),snocF,Fin.snoc_castSucc,Fin.snoc_last]

theorem fee_nonneg (s : Fin h → Stage α β) (hs : ∀ j, sound b q (s j))
    {x : Fin h → α} (hx : x ∈ src s) : 0 ≤ fee s x :=
  prod_nonneg fun j _ => (hs j).1 _ (Fintype.mem_piFinset.mp hx j)

theorem next_bound (s : Fin (h+1) → Stage α β) (hs : sound b q (lastF s))
    (I : Finset ι) (F : (Fin (h+1) → α) → ι → ℂ) (x : Fin h → α) :
    ∑ a ∈ range b, (∑ ku ∈ (lastF s).outputs ×ˢ I, ‖nextF b s F a x ku‖^2)^q ≤
      ∑ v ∈ (lastF s).inputs, (lastF s).fee v * (∑ u ∈ I, ‖F (snocF x v) u‖^2)^q := by
  simp only [sum_product,nextF,norm_mul,carry_norm,mul_one]
  exact hs.2 ι I (fun v => F (snocF x v))

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
variable {α β ι : Type} {h b q : ℕ}

def moments (b q : ℕ) (s : Fin h → Stage α β) (I : Finset ι)
    (F : (Fin h → α) → ι → ℂ) :=
    ∑ i ∈ range (b^h), (∑ k ∈ dest s, ∑ u ∈ I, ‖emit b s (fun y => F y u) i k‖^2)^q
def bill (q : ℕ) (s : Fin h → Stage α β) (I : Finset ι)
    (F : (Fin h → α) → ι → ℂ) :=
    ∑ x ∈ src s, fee s x * (∑ u ∈ I, ‖F x u‖^2)^q

theorem moments_eq (hb : 0 < b) (s : Fin (h+1) → Stage α β)
    (I : Finset ι) (F : (Fin (h+1) → α) → ι → ℂ) :
    moments b q s I F = ∑ a ∈ range b,
      moments b q (initF s) ((lastF s).outputs ×ˢ I) (nextF b s F a) := by
  rw [moments, pow_succ, split_digits hb]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  rw [dest,peel]
  simp only [emit_eq hb,sum_product]

theorem bill_le (s : Fin (h+1) → Stage α β) (hs : ∀ j, sound b q (s j))
    (I : Finset ι) (F : (Fin (h+1) → α) → ι → ℂ) :
    ∑ a ∈ range b, bill q (initF s) ((lastF s).outputs ×ˢ I) (nextF b s F a)
      ≤ bill q s I F := by
  unfold bill
  rw [sum_comm, src, src, peel]
  apply sum_le_sum
  intro x hx
  have h0 := fee_nonneg (initF s) (fun i => hs i.castSucc) hx
  simpa only [fee_eq, mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left
    (next_bound s (hs (Fin.last h)) I F x) h0

theorem propagate (hb : 0 < b) (s : Fin h → Stage α β) (hs : ∀ j, sound b q (s j))
    (I : Finset ι) (F : (Fin h → α) → ι → ℂ) :
    moments b q s I F ≤ bill q s I F := by
  classical
  induction h generalizing ι with
  | zero =>
    simp [bill,moments,emit,packet,fee]
  | succ h ih =>
    rw [moments_eq hb]
    apply le_trans _ (bill_le s hs I F)
    exact sum_le_sum fun a _ =>
      ih (initF s) (fun j => hs j.castSucc) _ (nextF b s F a)

theorem scalar_bound (hb : 0 < b) (s : Fin h → Stage α β) (hs : ∀ j, sound b q (s j))
    (F : (Fin h → α) → ℂ) :
    ∑ i ∈ range (b^h), (∑ k ∈ dest s, ‖emit b s F i k‖^2)^q ≤
      ∑ x ∈ src s, fee s x * (‖F x‖^2)^q := by
  simpa only [bill,moments,sum_singleton] using
    propagate hb s hs ({()} : Finset Unit) (fun x _ => F x)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

abbrev Tag := Bool × ℕ
abbrev Key := ℤ × ℕ × ℕ
def tags : Finset Tag := univ ×ˢ range 2
def tag (z : Key) : Tag := (decide (z.1 < 0), z.2.2)

structure Site where
  pin : Bool
  a : ℕ
  a' : ℕ
  s : ℕ
  m : ℕ

namespace Site

variable (p : Site) (b d : ℕ)

def Good := if p.pin then p.a < b ∧ p.a' < b else p.s + p.m ≤ b ∧ b ≤ 2*p.m
def left := if p.pin then ({p.a} : Finset ℕ) else Ico p.s (p.s+p.m)
def right := if p.pin then ({p.a'} : Finset ℕ) else Ico p.s (p.s+p.m)
def lab (x y : ℕ) : Key := if p.pin then (0,0,0) else
    ((x:ℤ)-y, Nat.mod x d, Nat.mod y d)
def pieces (z : Key) := p.right.filter fun y => ∃ x ∈ p.left, p.lab d x y = z
def domain (t : Tag) := p.right.filter fun y =>
  (if p.pin then 0 else Nat.mod y d) = t.2

def off (t : Tag) := if p.pin then p.a' else if t.1 then b-1 else 0
def shift (t : Tag) (z : Key) := if p.pin then p.a else (z.1 + p.off b t).toNat

theorem left_lt (hp : p.Good b) {x : ℕ} (hx : x ∈ p.left) : x < b := by
  unfold left at hx
  unfold Good at hp
  split at hx <;> rename_i e
  · simp only [e, ite_true] at hp
    exact (mem_singleton.mp hx) ▸ hp.1
  simp only [ite_eq_right e] at hp
  exact (mem_Ico.mp hx).2.trans_le hp.1

theorem right_lt (hp : p.Good b) {y : ℕ} (hy : y ∈ p.right) : y < b := by
  unfold right at hy
  unfold Good at hp
  split at hy <;> rename_i e
  · simp only [e, ite_true] at hp
    exact (mem_singleton.mp hy) ▸ hp.2
  simp only [ite_eq_right e] at hp
  exact (mem_Ico.mp hy).2.trans_le hp.1

theorem fits {x y : ℕ} (hx : x ∈ p.left) (hy : y ∈ p.right)
    (hp : p.Good b) :
    let z := p.lab d x y
    p.shift b (tag z) z < b ∧ x + p.off b (tag z) = p.shift b (tag z) z + y := by
  have hx' := p.left_lt b hp hx
  have hy' := p.right_lt b hp hy
  by_cases h : p.pin = true
  · simp [left,h] at hx
    simp [right,h] at hy
    simp [shift,off,h]
    omega
  simp only [lab, tag, shift, off, ite_eq_right h, decide_eq_true_eq]
  split <;> omega

theorem tag_mem {x y : ℕ} (hd : d = 1 ∨ d = 2) : tag (p.lab d x y) ∈ tags := by
  simp only [tags, tag, lab, mem_product, mem_univ, true_and, mem_range]
  split
  · decide
  change y % d < 2
  rcases hd with rfl|rfl <;> omega

theorem eq_x {x y w : ℕ} (hx : x ∈ p.left) (hw : w ∈ p.left)
    (he : p.lab d x y = p.lab d w y) : x = w := by
  by_cases h : p.pin = true
  · simp only [left,h,ite_true,mem_singleton] at hx hw
    exact hx.trans hw.symm
  have := congrArg Prod.fst he
  simp only [lab,ite_eq_right h] at this
  omega

theorem same_lab {x y u v : ℕ} (hd : d = 1 ∨ d = 2)
    (hx : x ∈ p.left) (hy : y ∈ p.right) (hu : u ∈ p.left) (hv : v ∈ p.right)
    (hp : p.Good b) (ht : tag (p.lab d x y) = tag (p.lab d u v))
    (he : p.shift b (tag (p.lab d x y)) (p.lab d x y) =
          p.shift b (tag (p.lab d u v)) (p.lab d u v)) :
    p.lab d x y = p.lab d u v := by
  have ex := (p.fits b d hx hy hp).2
  have eu := (p.fits b d hu hv hp).2
  rw [he,ht] at ex
  have ey := congrArg Prod.snd ht
  unfold lab at ey ⊢
  split
  · rfl
  rename_i h
  simp only [ite_eq_right h,tag] at ey
  change y % d = v % d at ey
  change ((x:ℤ)-y, x % d, y % d) = ((u:ℤ)-v, u % d, v % d)
  simp only [Prod.mk.injEq]
  rcases hd with rfl|rfl <;> omega

def ord (t : Tag) (y : ℕ) : ℤ := if t.1 then -(y:ℤ) else y
def earlier (t : Tag) (y : ℕ) :=
  (p.domain d t).filter fun v => ord t v < ord t y
def rank (t : Tag) (y : ℕ) := (p.earlier d t y).card

theorem mem_dom {z : Key} {y : ℕ} (hy : y ∈ p.pieces d z) :
    y ∈ p.domain d (tag z) := by
  obtain ⟨hy',x,_,rfl⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy', by simp only [lab,tag]; split <;> rfl⟩

theorem downward (hd : d = 1 ∨ d = 2) {z : Key} {y v : ℕ}
    (hy : y ∈ p.pieces d z) (hv : v ∈ p.earlier d (tag z) y) :
    v ∈ p.pieces d z := by
  obtain ⟨hy',x,hx,rfl⟩ := mem_filter.mp hy
  obtain ⟨hv,ho⟩ := mem_filter.mp hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  apply mem_filter.mpr
  refine ⟨hv,?_⟩
  by_cases h : p.pin = true
  · exact ⟨x,hx,by simp [lab,h]⟩
  simp only [right,left,ite_eq_right h,mem_Ico] at hx hy' hv
  simp only [tag,lab,ite_eq_right h,ord,decide_eq_true_eq] at he ho
  let u := (v+x)-y
  have hu : p.s ≤ u ∧ u < p.s+p.m ∧ u + y = v + x := by
    unfold u
    split at ho <;> omega
  refine ⟨u,by simp [left,h,hu],?_⟩
  simp only [lab,ite_eq_right h,Prod.mk.injEq]
  change v % d = y % d at he
  change (u:ℤ)-v = (x:ℤ)-y ∧ u % d = x % d ∧ v % d = y % d
  rcases hd with rfl|rfl <;> omega

theorem rank_iff (hd : d = 1 ∨ d = 2) (z : Key) (y : ℕ)
    (hy : y ∈ p.domain d (tag z)) :
    p.rank d (tag z) y < (p.pieces d z).card ↔ y ∈ p.pieces d z := by
  constructor
  · intro h
    by_contra hne
    apply h.not_ge
    apply card_le_card
    intro v hv
    refine mem_filter.mpr ⟨p.mem_dom d hv,?_⟩
    rcases lt_trichotomy (ord (tag z) v) (ord (tag z) y) with e|e|e
    · exact e
    · have he : v = y := by unfold ord at e; split at e <;> omega
      exact (hne (he ▸ hv)).elim
    · exact (hne (p.downward d hd hv (mem_filter.mpr ⟨hy,e⟩))).elim
  · intro h
    refine card_lt_card ⟨fun _ hv => p.downward d hd h hv,?_⟩
    exact fun he => lt_irrefl _ (mem_filter.mp (he h)).2

theorem rank_strict {t : Tag} {v y : ℕ} (hv : v ∈ p.domain d t)
    (ho : ord t v < ord t y) : p.rank d t v < p.rank d t y := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨ha,hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,hl.trans ho⟩
  · intro hs
    exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨hv,ho⟩))).2

theorem rank_inj (t : Tag) : Set.InjOn (p.rank d t) ↑(p.domain d t) := by
  intro v hv y hy he
  rcases lt_trichotomy (ord t v) (ord t y) with e|e|e
  · exact ((p.rank_strict d hv e).ne he).elim
  · unfold ord at e
    split at e <;> omega
  · exact ((p.rank_strict d hy e).ne he.symm).elim

theorem pieces_le (hp : p.Good b) (z : Key) : (p.pieces d z).card ≤ b := by
  rw [← card_range b]
  exact card_le_card fun y hy => mem_range.mpr (p.right_lt b hp (mem_filter.mp hy).1)

theorem basic_le (hp : p.Good b) (t : Tag) :
    ∑ y ∈ p.domain d t, ((p.rank d t y : ℝ)+1)⁻¹ ≤ 1 + Real.log b := by
  have hs : (p.domain d t).image (p.rank d t) ⊆ range b := by
    apply image_subset_iff.mpr
    intro y hy
    apply mem_range.mpr
    have hh : p.rank d t y < (p.domain d t).card :=
      card_lt_card ⟨filter_subset _ _,fun he => lt_irrefl _ (mem_filter.mp (he hy)).2⟩
    apply hh.trans_le
    rw [← card_range b]
    exact card_le_card fun v hv => mem_range.mpr (p.right_lt b hp (mem_filter.mp hv).1)
  rw [← sum_image (f := fun i : ℕ => ((i:ℝ)+1)⁻¹) (p.rank_inj d t)]
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
  simpa [harmonic] using harmonic_le_one_add_log b

end Site
end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

def top (v i : ℕ) := (v / 2 ^ i + 1) * 2 ^ i
def last (n i : ℕ) := if n / 2 ^ i % 2 = 1 then n / 2 ^ i * 2 ^ i else 0

theorem top_pos (v i : ℕ) : v < top v i :=
  (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ i)).mp (lt_add_one _)

theorem last_le (n i : ℕ) : last n i ≤ n := by
  unfold last
  split
  · rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  · exact Nat.zero_le _

theorem step (v n i : ℕ) : (if top v i = last n i then (1 : ℂ) else 0) =
    (if v / 2 ^ i < n / 2 ^ i then (1 : ℂ) else 0) -
    (if v / 2 ^ (i+1) < n / 2 ^ (i+1) then (1 : ℂ) else 0) := by
  have hp : 0 < 2 ^ i := by positivity
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hi : top v i = last n i ↔ (v / 2 ^ i + 1 = n / 2 ^ i ∧ n / 2 ^ i % 2 = 1) := by
    unfold last
    split
    · rename_i he
      simp only [top, Nat.mul_left_inj hp.ne', he, and_true]
    · rename_i he
      simp only [ne_of_gt (Nat.zero_lt_of_lt (top_pos v i)), he, and_false]
  rw [if_congr hi rfl rfl]
  split_ifs <;> first | ring1 | exfalso; omega

theorem levels {n K : ℕ} (hn : n < 2 ^ K) (v : ℕ) :
    ∑ i ∈ range K, (if top v i = last n i then (1 : ℂ) else 0) =
      if v < n then 1 else 0 := by
  simp_rw [step, ← neg_sub (if v / 2 ^ (_+1) < n / 2 ^ (_+1) then (1:ℂ) else 0)]
  rw [sum_neg_distrib, sum_range_sub (fun i => if v / 2 ^ i < n / 2 ^ i then (1:ℂ) else 0)]
  simp [Nat.div_eq_of_lt hn]

abbrev D (h : ℕ) := Fin h → ℕ
variable {h : ℕ}

def cols (h K : ℕ) := Fintype.piFinset (fun _ : Fin h => range K)
def rightEnd (v i : D h) : D h := fun j => top (v j) (i j)
def mark (n i : D h) : D h := fun j => last (n j) (i j)

theorem cols_card (h K : ℕ) : (cols h K).card = K ^ h := by
  simp [cols, Fintype.card_piFinset]

theorem indicator_levels {n : D h} {K : ℕ} (hn : ∀ j, n j < 2 ^ K) (v : D h) :
    ∑ i ∈ cols h K, (if rightEnd v i = mark n i then (1 : ℂ) else 0) =
      if ∀ j, v j < n j then 1 else 0 := by
  classical
  have e := prod_univ_sum (fun _ : Fin h => range K)
    (fun j i => if top (v j) i = last (n j) i then (1 : ℂ) else 0)
  simp only [levels (hn _), prod_boole, mem_univ, forall_const] at e
  simpa only [cols, rightEnd, mark, funext_iff] using e.symm

variable {α : Type}
theorem sum_levels (S : Finset α) (v : α → D h) (A : α → ℂ)
    {n : D h} {K : ℕ} (hn : ∀ j, n j < 2 ^ K) :
    ∑ y ∈ S with ∀ j, v y j < n j, A y =
      ∑ i ∈ cols h K, ∑ y ∈ S with rightEnd (v y) i = mark n i, A y := by
  classical
  simp only [sum_filter]
  rw [sum_comm (s := cols h K)]
  apply sum_congr rfl
  intro y _
  have hh := congrArg (fun z => z * A y) (indicator_levels hn (v y))
  simpa only [sum_mul, ite_mul, one_mul, zero_mul] using hh.symm

theorem norm_add_bound (s : Finset α) (g : α → ℂ) :
    ‖∑ x ∈ s, g x‖ ^ 2 ≤ (s.card:ℝ) * ∑ x ∈ s, ‖g x‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s g) 2).trans
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖g i‖))

def price (v : D h) : ℝ := (∏ j, (v j : ℝ))⁻¹
def basic (v : D h) : ℝ := ∏ j, ((v j : ℝ)+1)⁻¹

theorem price_nn (v : D h) : 0 ≤ price v := by
  unfold price
  positivity

theorem price_le (v i : D h) : price (rightEnd v i) ≤ basic v := by
  unfold price basic
  rw [prod_inv_distrib]
  apply (inv_le_inv₀ (by
    apply prod_pos; intro j _
    exact_mod_cast (show 0 < rightEnd v i j from Nat.zero_lt_of_lt (top_pos _ _))) (by positivity)).mpr
  apply prod_le_prod₀ (by intros; positivity)
  intro j _
  exact_mod_cast (show v j + 1 ≤ rightEnd v i j from top_pos _ _)

theorem level_price {n v i : D h} (e : rightEnd v i = mark n i) :
    price n ≤ price (mark n i) := by
  unfold price
  have hp (j : Fin h) : 0 < mark n i j := by
    rw [← e]
    exact Nat.zero_lt_of_lt (top_pos _ _)
  have ht (j : Fin h) : mark n i j ≤ n j := last_le _ _
  apply (inv_le_inv₀ _ _).mpr
  · apply prod_le_prod₀ (by intros; positivity)
    exact fun j _ => by exact_mod_cast ht j
  · exact prod_pos fun j _ => by exact_mod_cast (hp j).trans_le (ht j)
  · exact prod_pos fun j _ => by exact_mod_cast hp j

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
open scoped ComplexConjugate

theorem digit_inj {h b : ℕ} {r t : Fin h → ℕ}
    (hr : ∀ j, r j < b) (ht : ∀ j, t j < b) (he : vals b r = vals b t) : r = t := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ h ih =>
    let r' := fun i : Fin h => r i.castSucc
    let t' := fun i : Fin h => t i.castSucc
    have hr' : ∀ j, r' j < b := fun i => hr _
    have ht' : ∀ j, t' j < b := fun i => ht _
    have lr := digit_lt r' hr'
    have lt := digit_lt t' ht'
    unfold vals at he
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at he
    change vals b r' + r (Fin.last h) * b ^ h = vals b t' + t (Fin.last h) * b ^ h at he
    have le (i j a c : ℕ) (h₁ : a < b ^ h)
        (h₂ : a + i * b ^ h = c + j * b ^ h) : j ≤ i := by
      by_contra! hl
      have hh := Nat.mul_le_mul_right (b ^ h) hl
      rw [Nat.succ_mul] at hh
      omega
    have e := le_antisymm (le _ _ _ _ lt he.symm) (le _ _ _ _ lr he)
    rw [e] at he
    have he' := ih hr' ht' (Nat.add_right_cancel he)
    funext j
    exact Fin.lastCases e (fun i => congrFun he' i) j

variable {α : Type} {X : ℕ}

def transform (X : ℕ) (S : Finset α) (v : α → ℕ) (A : α → ℂ) (j : ℕ) :=
  ∑ y ∈ S, A y * e (-((j : ℝ) * v y / X))

theorem transform_sq (hX : 0 < X) (S : Finset α) (v : α → ℕ) (A : α → ℂ)
    (hl : ∀ y ∈ S, v y < X) (hi : Set.InjOn v ↑S) :
    ∑ j ∈ range X, ‖transform X S v A j‖ ^ 2 = (X : ℝ) * ∑ y ∈ S, ‖A y‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.mul_conj', transform, map_sum, map_mul, e_conj', neg_neg]
  calc
    _ = ∑ j ∈ range X, ∑ y ∈ S, ∑ t ∈ S, (A y * conj (A t)) *
        (e ((j : ℝ) * v t / X) * e (-((j : ℝ) * v y / X))) := by
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [sum_comm]
      simp_rw [← mul_sum]
      rw [sum_eq_single y]
      · rw [dft_ortho hX (hl y hy) (hl y hy), ite_eq_left rfl, mul_comm]
      · intro t ht hne
        rw [dft_ortho hX (hl y hy) (hl t ht), ite_eq_right (fun h => hne (hi ht hy h)), mul_zero]
      · exact fun h => (h hy).elim

def ker (X : ℕ) (F : ℕ → ℂ) (c j y : ℕ) :=
  ∑ i ∈ range X, ft X F i * e ((i : ℝ) * c / X) *
    e (-((i : ℝ) * y / X)) * e (-((j : ℝ) * i / X))

theorem ker_eq (hX : 0 < X) (F : ℕ → ℂ) {c j y x : ℕ}
    (hx : x < X) (he : x + c = j + y) : ker X F c j y = F x := by
  rw [invFt hX hx F]
  apply sum_congr rfl
  intro i _
  have he' : (x:ℝ) + c = j + y := by exact_mod_cast he
  simp only [mul_assoc, ← e_add']
  rw [show (i:ℝ)*c/X + -((i:ℝ)*y/X) + -((j:ℝ)*i/X) = -((i:ℝ)*x/X) by
    rw [show (x:ℝ) = j + y - c by linarith]
    ring]

theorem ker_sum (F : ℕ → ℂ) (c j : ℕ) (S : Finset α) (v : α → ℕ) (A : α → ℂ) :
    (∑ y ∈ S, ker X F c j (v y) * A y) =
      transform X (range X) id
        (fun i => ft X F i * e ((i:ℝ)*c/X) * transform X S v A i) j := by
  simp only [ker, transform, id_eq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

theorem ker_bound (hX : 0 < X) (F : ℕ → ℂ) (c : ℕ) (S : Finset α)
    (v : α → ℕ) (A : α → ℂ) (hl : ∀ y ∈ S, v y < X) (hi : Set.InjOn v ↑S)
    {L : ℝ} (hm : ∀ i ∈ range X, ‖ft X F i‖ ≤ L) :
    ∑ j ∈ range X, ‖∑ y ∈ S, ker X F c j (v y) * A y‖ ^ 2 ≤
      (X : ℝ)^2 * L^2 * ∑ y ∈ S, ‖A y‖^2 := by
  simp_rw [ker_sum]
  rw [transform_sq hX (range X) id _ (fun _ hi => mem_range.mp hi) (fun _ _ _ _ he => he)]
  simp only [norm_mul, e_norm', mul_one, mul_pow]
  calc
    _ ≤ (X : ℝ) * ∑ i ∈ range X, L ^ 2 * ‖transform X S v A i‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun i h => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hm i h) _) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, transform_sq hX S v A hl hi]; ring

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

variable {α β : Type}
theorem sum_fibers {δ : Type} [DecidableEq δ] (Z : Finset β) (S : Finset α)
    (r : α → δ) (t : β → δ)
    (f : β → α → ℂ) (B : α → ℝ)
    (hf : ∀ T ⊆ S, ∑ z ∈ Z, ‖∑ y ∈ T, f z y‖^2 ≤ ∑ y ∈ T, B y)
    (w : δ → ℝ) (hw : ∀ u, 0 ≤ w u) :
    ∑ z ∈ Z, w (t z) * ‖∑ y ∈ S with r y = t z, f z y‖^2 ≤
      ∑ y ∈ S, w (r y) * B y := by
  let D := Z.image t ∪ S.image r
  have ht : ∀ z ∈ Z, t z ∈ D := fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hr : ∀ y ∈ S, r y ∈ D := fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  rw [← sum_fiberwise_of_maps_to ht, ← sum_fiberwise_of_maps_to hr]
  apply sum_le_sum
  intro u _
  let T := S.filter (fun y => r y = u)
  calc
    _ = w u * ∑ z ∈ Z with t z = u, ‖∑ y ∈ T, f z y‖ ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]
    _ ≤ w u * ∑ y ∈ T, B y := by
      apply mul_le_mul_of_nonneg_left _ (hw u)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hf T (filter_subset _ _))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      exact fun y hy => by rw [(mem_filter.mp hy).2]

variable {h K X : ℕ}

theorem one_level (Z : Finset β) (S : Finset α) (v : α → D h) (n : β → D h)
    (f : β → α → ℂ) (B : α → ℝ) (hb : ∀ y ∈ S, 0 ≤ B y)
    (hf : ∀ T ⊆ S, ∑ z ∈ Z, ‖∑ y ∈ T, f z y‖^2 ≤ ∑ y ∈ T, B y)
    (i : D h) :
    ∑ z ∈ Z, price (n z) *
      ‖∑ y ∈ S with rightEnd (v y) i = mark (n z) i, f z y‖^2 ≤
      ∑ y ∈ S, basic (v y) * B y := by
  refine le_trans ?_ ((sum_fibers Z S (fun y => rightEnd (v y) i) (fun z => mark (n z) i)
    f B hf price price_nn).trans (sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right (price_le _ _) (hb y hy)))
  apply sum_le_sum
  intro z _
  by_cases hn : (S.filter (fun y => rightEnd (v y) i = mark (n z) i)).Nonempty
  · obtain ⟨y,hy⟩ := hn
    exact mul_le_mul_of_nonneg_right (level_price (mem_filter.mp hy).2) (sq_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp

theorem window (Z : Finset β) (S : Finset α) (v : α → D h) (n : β → D h)
    (hn : ∀ z ∈ Z, ∀ j, n z j < 2 ^ K)
    (f : β → α → ℂ) (B : α → ℝ) (hb : ∀ y ∈ S, 0 ≤ B y)
    (hf : ∀ T ⊆ S, ∑ z ∈ Z, ‖∑ y ∈ T, f z y‖^2 ≤ ∑ y ∈ T, B y) :
    ∑ z ∈ Z, price (n z) * ‖∑ y ∈ S with ∀ j, v y j < n z j, f z y‖^2 ≤
      ((K:ℝ)^h)^2 * ∑ y ∈ S, basic (v y) * B y := by
  let W (i : D h) (z : β) := ∑ y ∈ S with rightEnd (v y) i = mark (n z) i, f z y
  calc
    _ ≤ ((cols h K).card:ℝ) * ∑ z ∈ Z, ∑ i ∈ cols h K, price (n z) * ‖W i z‖ ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro z hz
      rw [sum_levels S v (f z) (hn z hz), ← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_add_bound (cols h K) (fun i => W i z))
        (price_nn _)
    _ ≤ ((cols h K).card:ℝ) * ∑ _i ∈ cols h K, ∑ y ∈ S, basic (v y) * B y := by
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        one_level Z S v n f B hb hf i) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, cols_card, Nat.cast_pow, sq, mul_assoc]

theorem ker_window (Z : Finset β) (S : Finset α) (v : α → D h) (n : β → D h)
    (hn : ∀ z ∈ Z, ∀ j, n z j < 2 ^ K)
    (hX : 0 < X) (F : ℕ → ℂ) (c : ℕ) (j : β → ℕ) (a : α → ℕ) (A : α → ℂ)
    (hj : ∀ z ∈ Z, j z < X) (hi : Set.InjOn j ↑Z)
    (ha : ∀ y ∈ S, a y < X) (hi' : Set.InjOn a ↑S)
    {L M : ℝ} (hm : ∀ i ∈ range X, ‖ft X F i‖ ≤ L) (hg : ∀ y ∈ S, ‖A y‖ ≤ M) :
    ∑ z ∈ Z, price (n z) *
      ‖∑ y ∈ S with ∀ l, v y l < n z l, ker X F c (j z) (a y) * A y‖ ^ 2 ≤
      ((K:ℝ)^h)^2 * ((∑ y ∈ S, basic (v y)) * ((X:ℝ)^2 * L^2 * M^2)) := by
  rw [sum_mul]
  apply window Z S v n hn (fun z y => ker X F c (j z) (a y) * A y)
    (fun _ => (X:ℝ)^2 * L^2 * M^2) (by intros; positivity)
  intro T hT
  rw [← sum_image (f := fun k => ‖∑ y ∈ T, ker X F c k (a y) * A y‖^2) hi]
  have hs : Z.image j ⊆ range X := image_subset_iff.mpr fun z hz => mem_range.mpr (hj z hz)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (ker_bound hX F c T a A (fun y hy => ha y (hT hy))
    (fun _ h₁ _ h₂ e => hi' (hT h₁) (hT h₂) e) hm).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hg y (hT hy)) _) (by positivity)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
variable {h : ℕ}

abbrev Board (h : ℕ) := Fin h → Site
abbrev Lab (h : ℕ) := Fin h → Key
abbrev GroupTag (h : ℕ) := Fin h → Tag

def allTags (h : ℕ) := Fintype.piFinset fun _ : Fin h => tags
def family (z : Lab h) : GroupTag h := fun i => tag (z i)
def box (p : Board h) :=
  (Fintype.piFinset fun i => (p i).left) ×ˢ (Fintype.piFinset fun i => (p i).right)

def key (p : Board h) (d : ℕ) (r : D h × D h) : Lab h :=
  fun i => (p i).lab d (r.1 i) (r.2 i)
def fiber (p : Board h) (d : ℕ) (z : Lab h) :=
  (box p).filter fun r => key p d r = z
def seen (p : Board h) (d : ℕ) (t : GroupTag h) :=
  ((box p).image (key p d)).filter fun z => family z = t

def widths (p : Board h) (d : ℕ) (z : Lab h) : D h :=
  fun i => ((p i).pieces d (z i)).card
def tiles (p : Board h) (d : ℕ) (t : GroupTag h) :=
  Fintype.piFinset fun i => (p i).domain d (t i)
def ranks (p : Board h) (d : ℕ) (t : GroupTag h) (y : D h) : D h :=
  fun i => (p i).rank d (t i) (y i)
def offset (p : Board h) (b : ℕ) (t : GroupTag h) :=
  vals b (fun i => (p i).off b (t i))
def vector (p : Board h) (b : ℕ) (t : GroupTag h) (z : Lab h) : D h :=
  fun i => (p i).shift b (t i) (z i)
def place (p : Board h) (b : ℕ) (t : GroupTag h) (z : Lab h) :=
  vals b (vector p b t z)

variable {p : Board h} {b d : ℕ} {t : GroupTag h} {z : Lab h} {r : D h × D h}

theorem get_left (hr : r ∈ box p) (i : Fin h) : r.1 i ∈ (p i).left :=
  Fintype.mem_piFinset.mp (mem_product.mp hr).1 i

theorem get_right (hr : r ∈ box p) (i : Fin h) : r.2 i ∈ (p i).right :=
  Fintype.mem_piFinset.mp (mem_product.mp hr).2 i

theorem seen_spec (hz : z ∈ seen p d t) :
    ∃ r ∈ box p, key p d r = z ∧ family z = t := by
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  obtain ⟨r,hr,he⟩ := mem_image.mp hz
  exact ⟨r,hr,he,ht⟩

theorem vector_spec (hp : ∀ i, (p i).Good b) (hr : r ∈ box p)
    (ht : family (key p d r) = t) (i : Fin h) :
    vector p b t (key p d r) i < b ∧
      r.1 i + (p i).off b (t i) = vector p b t (key p d r) i + r.2 i := by
  subst t
  exact (p i).fits b d (get_left hr _) (get_right hr _) (hp i)

theorem val_spec (hp : ∀ i, (p i).Good b) (hr : r ∈ box p)
    (ht : family (key p d r) = t) :
    vals b r.1 + offset p b t = place p b t (key p d r) + vals b r.2 := by
  simp only [offset,place,vals,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Nat.add_mul, ← Nat.add_mul, (vector_spec hp hr ht i).2]

theorem place_lt (hp : ∀ i, (p i).Good b) (hz : z ∈ seen p d t) :
    place p b t z < b^h := by
  obtain ⟨r,hr,rfl,ht⟩ := seen_spec hz
  exact digit_lt _ (fun i => (vector_spec hp hr ht i).1)

theorem place_inj (hp : ∀ i, (p i).Good b) (hd : d = 1 ∨ d = 2) :
    Set.InjOn (place p b t) ↑(seen p d t) := by
  intro z hz w hw he
  obtain ⟨r,hr,rfl,ht⟩ := seen_spec hz
  obtain ⟨s,hs,rfl,hu⟩ := seen_spec hw
  have hh : vector p b t (key p d r) = vector p b t (key p d s) :=
    digit_inj (fun i => (vector_spec hp hr ht i).1) (fun i => (vector_spec hp hs hu i).1) he
  funext i
  have hv : (p i).shift b (t i) (key p d r i) = (p i).shift b (t i) (key p d s i) :=
    congrFun hh i
  apply (p i).same_lab b d hd (get_left hr _) (get_right hr _) (get_left hs _) (get_right hs _) (hp i)
  · exact congrFun (ht.trans hu.symm) i
  · change (p i).shift b (family (key p d r) i) (key p d r i) =
        (p i).shift b (family (key p d s) i) (key p d s i)
    rw [ht,hu,hv]

theorem snd_inj : Set.InjOn (@Prod.snd (D h) (D h)) ↑(fiber p d z) := by
  rintro ⟨x,y⟩ hxy ⟨w,v⟩ hwv he
  change y = v at he
  subst v
  obtain ⟨hr,er⟩ := mem_filter.mp hxy
  obtain ⟨hs,es⟩ := mem_filter.mp hwv
  exact Prod.ext (funext fun i => (p i).eq_x d (get_left hr i) (get_left hs i)
    (congrFun (er.trans es.symm) i)) rfl

theorem snd_image (p : Board h) (d : ℕ) (z : Lab h) :
    (fiber p d z).image Prod.snd = Fintype.piFinset (fun i => (p i).pieces d (z i)) := by
  ext y
  rw [Fintype.mem_piFinset]
  constructor
  · intro hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact fun i => mem_filter.mpr ⟨get_right hr i, r.1 i, get_left hr i, congrFun he i⟩
  intro hy
  choose x hx hl using fun i => (mem_filter.mp (hy i)).2
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr hx,Fintype.mem_piFinset.mpr (fun i => (mem_filter.mp (hy i)).1)⟩,
      funext hl⟩,rfl⟩

theorem price_eq (p : Board h) (d : ℕ) (z : Lab h) :
    ((fiber p d z).card:ℝ)⁻¹ = price (widths p d z) := by
  rw [← card_image_of_injOn snd_inj, snd_image, Fintype.card_piFinset, Nat.cast_prod]
  rfl

theorem cut_image (hd : d = 1 ∨ d = 2) (p : Board h) (ht : family z = t) :
    (fiber p d z).image Prod.snd =
      (tiles p d t).filter fun y => ∀ i, ranks p d t y i < widths p d z i := by
  subst t
  rw [snd_image]
  ext y
  rw [mem_filter,Fintype.mem_piFinset,tiles,Fintype.mem_piFinset]
  constructor
  · intro hy
    have hm := fun i => (p i).mem_dom d (hy i)
    exact ⟨hm,fun i => ((p i).rank_iff d hd (z i) _ (hm i)).mpr (hy i)⟩
  rintro ⟨hm,hu⟩ i
  exact ((p i).rank_iff d hd (z i) _ (hm i)).mp (hu i)

theorem sum_eq (hp : ∀ i, (p i).Good b) (hd : d = 1 ∨ d = 2)
    (hb : 0 < b) (ht : family z = t) (F G : ℕ → ℂ) :
    ∑ r ∈ fiber p d z, F (vals b r.1) * starRingEnd ℂ (G (vals b r.2)) =
      ∑ y ∈ tiles p d t with ∀ i, ranks p d t y i < widths p d z i,
      ker (b^h) F (offset p b t) (place p b t z) (vals b y) *
        starRingEnd ℂ (G (vals b y)) := by
  rw [← cut_image hd p ht, sum_image snd_inj]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr',he⟩ := mem_filter.mp hr
  subst z
  rw [ker_eq (pow_pos hb _) F
    (digit_lt r.1 fun i => (p i).left_lt b (hp i) (get_left hr' i)) (val_spec hp hr' ht)]

theorem total_basic (hp : ∀ i, (p i).Good b) (d : ℕ) (t : GroupTag h) :
    (∑ y ∈ tiles p d t, basic (ranks p d t y)) ≤ (1 + Real.log b) ^ h := by
  have e := prod_univ_sum (fun i => (p i).domain d (t i))
    (fun i y => (((p i).rank d (t i) y : ℝ)+1)⁻¹)
  unfold tiles basic ranks
  rw [← e]
  have hl := prod_le_prod₀ (s := univ)
    (fun i _ => show 0 ≤ ∑ y ∈ (p i).domain d (t i), (((p i).rank d (t i) y:ℝ)+1)⁻¹
      from sum_nonneg fun _ _ => by positivity)
    (fun i _ => (p i).basic_le b d (hp i) (t i))
  simpa using hl

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

variable {h b d K : ℕ} {p : Board h} {F G : ℕ → ℂ} {L M : ℝ}

def term (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) (z : Lab h) :=
  ((fiber p d z).card:ℝ)⁻¹ *
    ‖∑ r ∈ fiber p d z, F (vals b r.1) * starRingEnd ℂ (G (vals b r.2))‖ ^ 2

def output (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) :=
  ((box p).card:ℝ)⁻¹ * ∑ z ∈ (box p).image (key p d), term p b d F G z

theorem family_bound (hp : ∀ i, (p i).Good b) (hb : 0 < b)
    (hd : d = 1 ∨ d = 2) (hK : b < 2^K)
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ L)
    (hg : ∀ y ∈ range (b^h), ‖G y‖ ≤ M) (t : GroupTag h) :
    ∑ z ∈ seen p d t, term p b d F G z ≤
      ((K:ℝ)^h)^2 * ((1 + Real.log b)^h * (((b^h:ℕ):ℝ)^2 * L^2 * M^2)) := by
  have hl (y : D h) (hy : y ∈ tiles p d t) (i : Fin h) : y i < b :=
    (p i).right_lt b (hp i) (mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1
  have he (z : Lab h) (hz : z ∈ seen p d t) :
      term p b d F G z = price (widths p d z) *
        ‖∑ y ∈ tiles p d t with ∀ i, ranks p d t y i < widths p d z i,
          ker (b^h) F (offset p b t) (place p b t z) (vals b y) *
            starRingEnd ℂ (G (vals b y))‖^2 := by
    rw [term, price_eq, sum_eq hp hd hb (mem_filter.mp hz).2]
  rw [sum_congr rfl he]
  have hw := ker_window (seen p d t) (tiles p d t) (ranks p d t) (widths p d)
    (fun z _ i => ((p i).pieces_le b d (hp i) (z i)).trans_lt hK)
    (pow_pos hb h) F (offset p b t) (place p b t) (vals b)
    (fun y => starRingEnd ℂ (G (vals b y)))
    (fun _ hz => place_lt hp hz) (place_inj hp hd)
    (fun y hy => digit_lt y (hl y hy))
    (fun _ hx _ hy => digit_inj (hl _ hx) (hl _ hy))
    hm (M:=M) (fun y hy => by
      rw [Complex.norm_conj]
      exact hg _ (mem_range.mpr (digit_lt _ (hl _ hy))))
  exact hw.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (total_basic hp d t) (by positivity)) (by positivity))

theorem dyadic_bound (hp : ∀ i, (p i).Good b) (hb : 0 < b)
    (hd : d = 1 ∨ d = 2) (hK : b < 2^K)
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ L)
    (hg : ∀ y ∈ range (b^h), ‖G y‖ ≤ M) :
    output p b d F G ≤ ((box p).card:ℝ)⁻¹ *
      ((4 * (K:ℝ)^2 * (1 + Real.log b))^h * (((b^h:ℕ):ℝ)^2 * L^2 * M^2)) := by
  have ht : ∀ z ∈ (box p).image (key p d), family z ∈ allTags h := by
    intro z hz
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun i => (p i).tag_mem d hd
  unfold output
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_fiberwise_of_maps_to ht]
  apply (sum_le_sum (s:=allTags h) (fun t _ => family_bound hp hb hd hK hm hg t)).trans
  have he : (allTags h).card = 4^h := by
    simp [allTags,Fintype.card_piFinset,tags]
    <;> norm_num
  rw [sum_const, nsmul_eq_mul, he]
  push_cast
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm h 2]
  exact le_of_eq (by ring)

theorem lower_box (hp : ∀ i, (p i).Good b)
    (U : Finset (Fin h)) (hf : ∀ i, (p i).pin = true ↔ i ∈ U) :
    ((b^h:ℕ):ℝ)^2 ≤ ((2:ℝ)^(2*h) * (b:ℝ)^(2*U.card)) * (box p).card := by
  have size (s : Fin h → Finset ℕ)
      (hs : ∀ i, s i = (p i).left ∨ s i = (p i).right) :
      (b:ℝ)^h ≤ (2^h * (b:ℝ)^U.card) * (Fintype.piFinset s).card := by
    have he (i : Fin h) : (b:ℝ) ≤ 2 * (if i ∈ U then (b:ℝ) else 1) * (s i).card := by
      have H := hp i
      by_cases e : i ∈ U
      · have c : (s i).card = 1 := by
          rcases hs i with hx|hx <;> simp [hx, Site.left, Site.right,(hf i).mpr e]
        rw [ite_eq_left e,c,Nat.cast_one,mul_one]
        linarith [Nat.cast_nonneg (α:=ℝ) b]
      have hi := (hf i).not.mpr e
      have c : (s i).card = (p i).m := by
        rcases hs i with hx|hx <;> simp [hx, Site.left, Site.right,hi]
      rw [ite_eq_right e,c,mul_one]
      rw [Site.Good,ite_eq_right hi] at H
      exact_mod_cast H.2
    have hh := prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) b) (fun i _ => he i)
    rw [prod_mul_distrib, prod_mul_distrib] at hh
    simpa [prod_ite,Fintype.card_piFinset] using hh
  have hl := size (fun i => (p i).left) (fun _ => Or.inl rfl)
  have hr := size (fun i => (p i).right) (fun _ => Or.inr rfl)
  rw [Nat.cast_pow,sq,box,card_product,Nat.cast_mul]
  apply (mul_le_mul hl hr (by positivity) (by positivity)).trans_eq
  rw [Nat.mul_comm 2 h, Nat.mul_comm 2 U.card, pow_mul, pow_mul]
  ring

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset
open scoped ComplexConjugate

variable {h b d : ℕ} {p : Board h} {F G : ℕ → ℂ}

def domain₁ (p : Board h) := Fintype.piFinset fun i => (p i).left
def domain₂ (p : Board h) := Fintype.piFinset fun i => (p i).right

theorem domain₁_bound (hp : ∀ i, (p i).Good b) (F : ℕ → ℂ) :
    ∑ v ∈ domain₁ p, ‖F (vals b v)‖^2 ≤ ∑ i ∈ range (b^h), ‖F i‖^2 := by
  have hx (v : D h) (hv : v ∈ domain₁ p) (j : Fin h) : v j < b :=
    (p j).left_lt b (hp j) (Fintype.mem_piFinset.mp hv j)
  have hi : Set.InjOn (vals b) ↑(domain₁ p) :=
    fun v hv u hu => digit_inj (hx v hv) (hx u hu)
  rw [← sum_image (f:=fun i => ‖F i‖^2) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  exact image_subset_iff.mpr fun v hv => mem_range.mpr (digit_lt v (hx v hv))

def blockSum (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) (z : Lab h) : ℂ :=
  ∑ r ∈ fiber p d z, F (vals b r.1) * conj (G (vals b r.2))

def evalBlock (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) (z : Lab h) : ℂ :=
  ((fiber p d z).card:ℂ)⁻¹ * conj (blockSum p b d F G z)

def mass (p : Board h) (d : ℕ) (A : Lab h → ℂ) : ℝ :=
  ∑ z ∈ (box p).image (key p d), ((fiber p d z).card:ℝ) * ‖A z‖^2

def energy (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) : ℝ :=
  ∑ z ∈ (box p).image (key p d), term p b d F G z

def pairing (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) (A : Lab h → ℂ) : ℂ :=
  ∑ r ∈ box p, F (vals b r.1) * conj (G (vals b r.2)) * A (key p d r)

theorem mass_eval (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) :
    mass p d (evalBlock p b d F G) = energy p b d F G := by
  apply sum_congr rfl
  intro z _
  simp only [evalBlock, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_conj,
    term, blockSum, mul_pow]
  rw [sq (((fiber p d z).card:ℝ)⁻¹), ← mul_assoc, ← mul_assoc, mul_inv_cancel₀, one_mul]
  rename_i hz
  obtain ⟨r,hr,he⟩ := mem_image.mp hz
  exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,he⟩⟩).ne'

theorem pairing_eval (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) :
    pairing p b d F G (evalBlock p b d F G) = (energy p b d F G:ℂ) := by
  unfold pairing energy
  rw [← sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem (key p d) hr),
    Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  calc
    _ = blockSum p b d F G z * evalBlock p b d F G z := by
      rw [blockSum, sum_mul]
      apply sum_congr rfl
      intro r hr
      rw [(mem_filter.mp hr).2]
    _ = _ := by
      rw [evalBlock, mul_left_comm, Complex.mul_conj']
      simp only [term, blockSum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_pow]

theorem energy_nonneg (p : Board h) (b d : ℕ) (F G : ℕ → ℂ) :
    0 ≤ energy p b d F G := by
  rw [← mass_eval]
  exact sum_nonneg fun _ _ => by positivity

theorem from_pairing {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ A, ‖pairing p b d F G A‖ ^ 2 ≤ C * mass p d A) :
    energy p b d F G ≤ C := by
  have hh := hp (evalBlock p b d F G)
  rw [pairing_eval, mass_eval, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hh
  by_contra! h
  exact hh.not_gt (by rw [sq]; exact mul_lt_mul_of_pos_right h (hc.trans_lt h))

def response (p : Board h) (b d : ℕ) (G : ℕ → ℂ) (A : Lab h → ℂ) (i : ℕ) :=
  ∑ r ∈ box p, e (-((i:ℝ) * vals b r.1 / ↑(b^h:ℕ))) * conj (G (vals b r.2)) * A (key p d r)

theorem pairing_fourier (hp : ∀ i, (p i).Good b) (hb : 0 < b)
    (d : ℕ) (F G : ℕ → ℂ) (A : Lab h → ℂ) :
    pairing p b d F G A = ∑ i ∈ range (b^h), ft (b^h) F i * response p b d G A i := by
  simp only [pairing, response, mul_sum]
  rw [sum_comm (s:=range (b^h))]
  apply sum_congr rfl
  intro r hr
  rw [invFt (pow_pos hb _) (digit_lt r.1 fun i => (p i).left_lt b (hp i) (get_left hr i)) F]
  simp only [sum_mul, mul_assoc]

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

theorem mean_pow_bound {ι : Type} (S : Finset ι) (u w : ι → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hw : ∀ i ∈ S, 0 ≤ w i) (k : ℕ) :
    (∑ i ∈ S, u i * w i)^(k+1) ≤ (∑ i ∈ S, u i)^k * ∑ i ∈ S, u i * (w i)^(k+1) := by
  rcases (sum_nonneg hu).eq_or_lt with he|hp
  · have hzero := (sum_eq_zero_iff_of_nonneg hu).mp he.symm
    rw [sum_eq_zero fun i hi => by rw [hzero i hi,zero_mul], zero_pow (by omega : k+1 ≠ 0)]
    exact mul_nonneg (pow_nonneg (sum_nonneg hu) _) (sum_nonneg fun i hi =>
      mul_nonneg (hu i hi) (pow_nonneg (hw i hi) _))
  have he := (convexOn_pow (𝕜:=ℝ) (k+1)).map_centerMass_le hu hp
    (p:=w) (fun i hi => hw i hi)
  simp only [centerMass,smul_eq_mul,Function.comp_apply,mul_pow,inv_pow] at he
  rw [← div_eq_inv_mul,← div_eq_inv_mul] at he
  have hh := (div_le_div_iff₀ (pow_pos hp (k+1)) hp).mp he
  apply le_of_mul_le_mul_right _ hp
  rw [pow_succ (∑ i ∈ S, u i)] at hh
  exact hh.trans_eq (by ring)

theorem weighted_cs {ι : Type} (S : Finset ι) (a c : ι → ℂ) (w v : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (hc : ∀ i ∈ S, ‖c i‖^2 ≤ w i * v i) :
    ‖∑ i ∈ S, a i * c i‖^2 ≤ (∑ i ∈ S, ‖a i‖^2 * w i) * ∑ i ∈ S, v i := by
  have hh (i : ι) (hi : i ∈ S) :
      ‖a i * c i‖ ≤ (‖a i‖ * Real.sqrt (w i)) * Real.sqrt (v i) := by
    rw [norm_mul, mul_assoc, ← Real.sqrt_mul (hw i hi)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hc i hi)
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum hh)) 2).trans
  have eq₁ : (∑ i ∈ S, (‖a i‖ * Real.sqrt (w i))^2) = ∑ i ∈ S, ‖a i‖^2 * w i :=
    sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hw i hi)]
  have eq₂ : (∑ i ∈ S, (Real.sqrt (v i))^2) = ∑ i ∈ S, v i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hv i hi)
  rw [← eq₁, ← eq₂]
  apply sum_mul_sq_le_sq_mul_sq

variable {h b d : ℕ} {p : Board h} {F G : ℕ → ℂ}

theorem dual_energy (hp : ∀ i, (p i).Good b) (hb : 0 < b)
    (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i ∈ range (b^h), 0 ≤ w i)
    (hresp : ∀ A, ∃ v : ℕ → ℝ,
      (∀ i ∈ range (b^h), 0 ≤ v i) ∧
      (∀ i ∈ range (b^h), ‖response p b d G A i‖^2 ≤ w i * v i) ∧
        ∑ i ∈ range (b^h), v i ≤ C * mass p d A) :
    energy p b d F G ≤ (∑ i ∈ range (b^h), ‖ft (b^h) F i‖^2 * w i) * C := by
  have hs := sum_nonneg (s:=range (b^h))
    (fun i hi => mul_nonneg (sq_nonneg ‖ft (b^h) F i‖) (hw i hi))
  apply from_pairing (mul_nonneg hs hC)
  intro A
  obtain ⟨v,hv,hvc,hvs⟩ := hresp A
  rw [pairing_fourier hp hb, mul_assoc]
  exact (weighted_cs _ _ _ w v hw hv hvc).trans (mul_le_mul_of_nonneg_left hvs hs)

theorem concentrate {X : ℕ} (hX : 0 < X) (F : ℕ → ℂ) (w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ i ∈ range X, 0 ≤ w i)
    {L B : ℝ} (hm : ∀ i ∈ range X, ‖ft X F i‖ ≤ L)
    (h₂ : (X:ℝ)⁻¹ * ∑ x ∈ range X, ‖F x‖^2 ≤ B) :
    (∑ i ∈ range X, ‖ft X F i‖^2 * w i)^(k+1) ≤ B^k * (L^2 * ∑ i ∈ range X, w i^(k+1)) := by
  rw [← parsevalFt hX] at h₂
  apply (mean_pow_bound (range X) (fun i => ‖ft X F i‖^2) w
    (fun _ _ => sq_nonneg _) hw k).trans
  refine mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) h₂ _) ?_
    (sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (pow_nonneg (hw i hi) _))
    (pow_nonneg ((sum_nonneg fun _ _ => sq_nonneg _).trans h₂) _)
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hm i hi) _) (pow_nonneg (hw i hi) _)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

variable {β : Type} {h b d q : ℕ}

def Site.labels (p : Site) (d : ℕ) :=
  (p.left ×ˢ p.right).image (fun r => p.lab d r.1 r.2)
def Site.diff (p : Site) (z : Key) : ℤ :=
  if p.pin then (p.a:ℤ)-p.a' else z.1

theorem diff_lab {p : Site} {x y : ℕ} (hx : x ∈ p.left) (hy : y ∈ p.right) :
    p.diff (p.lab d x y) + y = (x:ℤ) := by
  by_cases h : p.pin = true
  · simp [Site.left,h] at hx
    simp [Site.right,h] at hy
    simp [Site.diff,h,hx,hy]
  simp [Site.diff,Site.lab,h]

def allLabels (p : Board h) (d : ℕ) := Fintype.piFinset fun j => (p j).labels d
theorem allLabels_eq (p : Board h) (d : ℕ) :
    allLabels p d = (box p).image (key p d) := by
  ext z
  rw [allLabels,Fintype.mem_piFinset,mem_image]
  constructor
  · intro hz
    choose r hr he using fun j => mem_image.mp (hz j)
    exact ⟨(fun j => (r j).1,fun j => (r j).2),mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun j => (mem_product.mp (hr j)).1,
      Fintype.mem_piFinset.mpr fun j => (mem_product.mp (hr j)).2⟩,funext he⟩
  rintro ⟨r,hr,rfl⟩ j
  exact mem_image.mpr ⟨(r.1 j,r.2 j),mem_product.mpr ⟨get_left hr j,get_right hr j⟩,rfl⟩

def okPair (p : Board h) (d : ℕ) (z : Lab h) (y : D h) :=
  ∀ j, y j ∈ (p j).pieces d (z j)

theorem reindex (p : Board h) (d : ℕ) (H : Lab h → D h → ℂ) :
    ∑ r ∈ box p, H (key p d r) r.2 =
    ∑ z ∈ allLabels p d, ∑ y ∈ domain₂ p, if ∀ j, y j ∈ (p j).pieces d (z j)
        then H z y else 0 := by
  rw [allLabels_eq,← sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem (key p d) hr)]
  apply sum_congr rfl
  intro z _
  have eq : (domain₂ p).filter (fun y => ∀ j, y j ∈ (p j).pieces d (z j)) =
      (fiber p d z).image Prod.snd := by
    rw [snd_image]
    ext y
    rw [mem_filter,Fintype.mem_piFinset]
    exact and_iff_right_of_imp fun hy =>
      Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (hy i)).1
  rw [← sum_filter,eq,sum_image snd_inj]
  apply sum_congr rfl
  intro r hr
  rw [(mem_filter.mp hr).2]

structure Channel (β : Type) where
  slots : Finset β
  a : Key → β → ℂ
  g : ℕ → β → ℂ
  μ : ℕ → ℝ

namespace Channel

def keyStage (c : Channel β) (p : Site) (b d : ℕ) : Stage Key β where
  inputs := p.labels d
  outputs := c.slots
  charge := p.diff
  coef := c.a
  fee z := (b:ℝ) * (p.pieces d z).card

def pointStage (c : Channel β) (p : Site) : Stage ℕ β where
  inputs := p.right
  outputs := c.slots
  charge y := y
  coef := c.g
  fee := c.μ

structure Admissible (c : Channel β) (p : Site) (b d q : ℕ) : Prop where
  exact_value : ∀ z ∈ p.labels d, ∀ y ∈ p.right,
    (∑ k ∈ c.slots, c.a z k * c.g y k) =
      if y ∈ p.pieces d z then 1 else 0
  key_ok : sound b 1 (c.keyStage p b d)
  point_ok : sound b q (c.pointStage p)

end Channel

abbrev ks (c : Fin h → Channel β) (p : Board h) (b d : ℕ) :=
  fun j => (c j).keyStage (p j) b d
abbrev gs (c : Fin h → Channel β) (p : Board h) :=
  fun j => (c j).pointStage (p j)

theorem ks_fee (c : Fin h → Channel β) (p : Board h) (b d : ℕ) (z : Lab h) :
    fee (ks c p b d) z = (b:ℝ)^h * (fiber p d z).card := by
  rw [← card_image_of_injOn snd_inj, snd_image, Fintype.card_piFinset, Nat.cast_prod]
  simp [fee,ks,Channel.keyStage,prod_mul_distrib]

theorem wave_sum (b i : ℕ) (j : Fin h) (u v : ℤ) :
    wave b h j i u * wave b h j i v = wave b h j i (u+v) := by
  rw [wave,wave,wave,← e_add']
  congr 1
  push_cast
  ring

theorem wave_product (b i : ℕ) (x : D h) :
    (∏ j, wave b h j i (x j)) = e (-((i:ℝ)*vals b x / ↑(b^h:ℕ))) := by
  have e_sum (S : Finset (Fin h)) (f : Fin h → ℝ) :
      ∏ j ∈ S, e (f j) = e (∑ j ∈ S, f j) := by
    induction S using Finset.induction_on with
    | empty => simp [e]
    | insert j S hj ih => rw [prod_insert hj,sum_insert hj,e_add',ih]
  unfold wave
  rw [e_sum,vals]
  congr 1
  push_cast
  simp only [mul_sum,sum_div,sum_neg_distrib,mul_assoc]

end
end DigitCover

namespace DigitCover.Op
noncomputable section
open Finset

variable {ι υ : Type} {h b : ℕ} {r : ℝ}

def size (r : ℝ) (n : ℕ) (a : ℕ → ℝ) :=
  (∑ i ∈ range n, a i ^ r)^r⁻¹

theorem size_nonneg (r : ℝ) (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ size r n a :=
  Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) _

def subsize (b h : ℕ) (r : ℝ) (a : ℕ → ℝ) (u : ℕ) :=
  size r (b^h) (fun i => a (u+b*i))

theorem size_split (hb : 0 < b) (hr : 0 < r)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    size r b (subsize b h r a) = size r (b^(h+1)) a := by
  rw [size,size,pow_succ,split_digits hb]
  congr 1
  apply sum_congr rfl
  intro u _
  exact Real.rpow_inv_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (ha (u+b*i)) _) hr.ne'

structure Model where
  ys : Finset ℕ
  zs : Finset Key
  wt : ℕ → ℝ
  shift : Key → ℤ
  matrix : Key → ℕ → ℂ

namespace Model

def entry (m : Model) (b : ℕ) (t : ℝ) (u : ℕ) (z : Key) (y : ℕ) :=
  m.matrix z y * e (-(t * ↑(m.shift z + y))) * tone b u (m.shift z + y)

def gain (m : Model) (b : ℕ) (r : ℝ) :=
  (∀ y ∈ m.ys, 0 ≤ m.wt y) ∧
  ∀ (ι υ : Type) (I : Finset ι) (J : Finset υ)
    (G : ℕ → ι → ℂ) (V : ℕ → ℕ → υ → ℂ) (a : ℕ → ℝ),
    (∀ u, 0 ≤ a u) →
    (∀ u ∈ range b, ∀ c : ℕ → ℂ,
      (∑ v ∈ J, ‖∑ y ∈ m.ys, c y * V u y v‖^2) ≤
        a u * ∑ i ∈ I, ‖∑ y ∈ m.ys, c y * G y i‖^2) →
    ∀ t : ℝ, (∑ z ∈ m.zs, ∑ v ∈ J,
      ‖∑ u ∈ range b, ∑ y ∈ m.ys, m.entry b t u z y * V u y v‖^2) ≤
       size r b a * ∑ y ∈ m.ys, m.wt y * ∑ i ∈ I, ‖G y i‖^2

end Model

abbrev Y (m : Fin h → Model) := Fintype.piFinset fun j => (m j).ys
abbrev Z (m : Fin h → Model) := Fintype.piFinset fun j => (m j).zs
def weight (m : Fin h → Model) (y : D h) := ∏ j, (m j).wt (y j)

def recipe (m : Fin h → Model) (b : ℕ) (θ : Fin h → ℝ) (i : ℕ)
    (z : Lab h) (y : D h) :=
  ∏ j, (m j).matrix (z j) (y j) * e (-(θ j * ↑((m j).shift (z j) + y j))) *
          wave b h j i ((m j).shift (z j) + y j)

def action (m : Fin h → Model) (b : ℕ) (θ : Fin h → ℝ) (f : ℕ → ℂ) (G : D h → ℂ)
    (z : Lab h) :=
  ∑ i ∈ range (b^h), ∑ y ∈ Y m, recipe m b θ i z y * (f i * G y)

def descend (b : ℕ) (θ : Fin (h+1) → ℝ) (u : ℕ) (j : Fin h) :=
  θ j.castSucc + (u:ℝ) * (b:ℝ)^j.val / (b:ℝ)^(h+1)

theorem entry_lower (hb : 0 < b) (t : ℝ) (u i : ℕ) (j : Fin h) (a : ℤ) (c : ℂ) :
    c * e (-(t * (a:ℝ))) * wave b (h+1) j.castSucc (u+b*i) a =
      c * e (-((t + (u:ℝ)*b^j.val/(b:ℝ)^(h+1)) * (a:ℝ))) * wave b h j i a := by
  rw [wave_lower hb,← mul_assoc, mul_assoc c _ (wave ..)]
  congr 2
  rw [wave,← e_add', Fin.val_castSucc]
  congr 1
  ring

theorem recipe_eq (hb : 0 < b) (m : Fin (h+1) → Model) (θ : Fin (h+1) → ℝ)
    (u i : ℕ) (z : Lab h) (y : D h) (w : Key) (v : ℕ) :
    recipe m b θ (u+b*i) (snocF z w) (snocF y v) =
      recipe (initF m) b (descend b θ u) i z y * (lastF m).entry b (lastF θ) u w v := by
  rw [recipe,Fin.prod_univ_castSucc]
  simp only [snocF,Fin.snoc_last,Fin.snoc_castSucc,entry_lower hb,wave_top hb]
  rfl

def child (m : Fin (h+1) → Model) (b : ℕ) (θ : Fin (h+1) → ℝ) (f : ℕ → ℂ)
    (G : D (h+1) → ℂ) (u v : ℕ) :=
  action (initF m) b (descend b θ u) (fun i => f (u+b*i)) (fun y => G (snocF y v))

theorem action_eq (hb : 0 < b) (m : Fin (h+1) → Model) (θ : Fin (h+1) → ℝ)
    (f : ℕ → ℂ) (G : D (h+1) → ℂ) (z : Lab h) (w : Key) :
    action m b θ f G (snocF z w) =
      ∑ u ∈ range b, ∑ v ∈ (lastF m).ys,
        (lastF m).entry b (lastF θ) u w v * child m b θ f G u v z := by
  rw [action,pow_succ,split_digits hb]
  apply sum_congr rfl
  intro u _
  simp_rw [show Y m = Fintype.piFinset (fun j => (m j).ys) from rfl,peel]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [child,action,mul_sum,recipe_eq hb]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

end
end DigitCover.Op

namespace DigitCover.Op
noncomputable section
open Finset

variable {h b : ℕ} {r : ℝ}
def amplifies (m : Fin h → Model) (b : ℕ) (r : ℝ) :=
  ∀ (θ : Fin h → ℝ) (f : ℕ → ℂ) (G : D h → ℂ),
    ∑ z ∈ Z m, ‖action m b θ f G z‖^2 ≤
      size r (b^h) (fun i => ‖f i‖^2) * ∑ y ∈ Y m, weight m y * ‖G y‖^2

theorem weight_nonneg (m : Fin h → Model) (hm : ∀ j, (m j).gain b r)
    (y : D h) (hy : y ∈ Y m) :
    0 ≤ weight m y :=
  prod_nonneg fun j _ => (hm j).1 _ (Fintype.mem_piFinset.mp hy j)

def weighted (m : Fin (h+1) → Model) (G : D (h+1) → ℂ) (v : ℕ) (y : D h) :=
  (Real.sqrt (weight (initF m) y) : ℂ) * G (snocF y v)

theorem weighted_flat (m : Fin (h+1) → Model) (hm : ∀ j, (m j).gain b r)
    (G : D (h+1) → ℂ) :
    (∑ v ∈ (lastF m).ys, (lastF m).wt v *
      ∑ y ∈ Y (initF m), ‖weighted m G v y‖^2) =
       ∑ x ∈ Y m, weight m x * ‖G x‖^2 := by
  rw [Y, Y, peel]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro v _
  have hw := weight_nonneg (initF m) (fun j => hm j.castSucc) y hy
  rw [weighted,norm_mul,mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,Real.sq_sqrt hw]
  conv_rhs => rw [weight,Fin.prod_univ_castSucc]
  simp only [snocF,Fin.snoc_last,Fin.snoc_castSucc,weight,initF,lastF]
  ring

theorem action_combo (m : Fin (h+1) → Model) (θ : Fin (h+1) → ℝ)
    (f : ℕ → ℂ) (G : D (h+1) → ℂ) (u : ℕ) (c : ℕ → ℂ) (z : Lab h) :
    ∑ v ∈ (lastF m).ys, c v * child m b θ f G u v z =
      action (initF m) b (descend b θ u) (fun i => f (u+b*i))
        (fun y => ∑ v ∈ (lastF m).ys, c v * G (snocF y v)) z := by
  simp only [child,action,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro v _
  ring

theorem amplitude (m : Fin (h+1) → Model) (hm : ∀ j, (m j).gain b r)
    (ih : amplifies (initF m) b r) (θ : Fin (h+1) → ℝ)
    (f : ℕ → ℂ) (G : D (h+1) → ℂ) (u : ℕ) (c : ℕ → ℂ) :
    (∑ z ∈ Z (initF m), ‖∑ v ∈ (lastF m).ys, c v * child m b θ f G u v z‖^2) ≤
      subsize b h r (fun i => ‖f i‖^2) u *
        ∑ y ∈ Y (initF m), ‖∑ v ∈ (lastF m).ys, c v * weighted m G v y‖^2 := by
  simp_rw [action_combo]
  apply le_trans (ih _ _ _)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro y hy
  have hw := weight_nonneg (initF m) (fun j => hm j.castSucc) y hy
  simp_rw [weighted, mul_left_comm (c _) ((Real.sqrt _ : ℝ) : ℂ), ← mul_sum]
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw]

theorem amplify (hb : 0 < b) (hr : 0 < r) (m : Fin h → Model)
    (hm : ∀ j, (m j).gain b r) : amplifies m b r := by
  classical
  induction h with
  | zero =>
    intro θ f G
    simp only [pow_zero, size,range_one,sum_singleton,
      Real.rpow_rpow_inv (sq_nonneg _) hr.ne']
    simp [action,recipe,weight,mul_pow]
  | succ h ih =>
    intro θ f G
    have he := (hm (Fin.last h)).2 (D h) (Lab h) (Y (initF m)) (Z (initF m))
      (weighted m G) (child m b θ f G) (subsize b h r (fun i => ‖f i‖^2))
      (fun _ => size_nonneg _ _ _ (fun _ => sq_nonneg _))
      (fun u _ => amplitude m hm (ih _ (fun j => hm j.castSucc)) θ f G u) (lastF θ)
    rw [size_split hb hr _ (fun _ => sq_nonneg _),weighted_flat m hm G] at he
    rw [Z,peel,sum_comm]
    simp_rw [action_eq hb]
    exact he

end
end DigitCover.Op

namespace DigitCover.Op
noncomputable section
open Finset
open scoped ComplexConjugate
variable {h b d : ℕ} {p : Board h}

def incidence (u : Site) (d : ℕ) (μ : ℕ → ℝ) : Model where
  ys := u.right
  zs := u.labels d
  wt := μ
  shift := u.diff
  matrix z y := if y ∈ u.pieces d z then (Real.sqrt (u.pieces d z).card : ℂ)⁻¹ else 0

def models (p : Board h) (d : ℕ) (μ : Fin h → ℕ → ℝ) :=
  fun j => incidence (p j) d (μ j)
def unitFee (p : Board h) (d : ℕ) (z : Lab h) :=
  ∏ j, (Real.sqrt ((p j).pieces d (z j)).card : ℂ)⁻¹

theorem unitFee_sq (p : Board h) (d : ℕ) (z : Lab h) :
    ‖unitFee p d z‖^2 = ((fiber p d z).card:ℝ)⁻¹ := by
  rw [unitFee,norm_prod,← card_image_of_injOn snd_inj, snd_image,
    Fintype.card_piFinset,Nat.cast_prod,← prod_pow]
  simp only [norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _),prod_inv_distrib]

theorem recipe_val (μ : Fin h → ℕ → ℝ) (r : D h × D h) (hr : r ∈ box p) (i : ℕ) :
    recipe (models p d μ) b 0 i (key p d r) r.2 =
      unitFee p d (key p d r) * e (-((i:ℝ) * vals b r.1 / ↑(b^h:ℕ))) := by
  have hp (j : Fin h) : r.2 j ∈ (p j).pieces d (key p d r j) :=
    mem_filter.mpr ⟨get_right hr j, r.1 j, get_left hr j, rfl⟩
  have hd (j : Fin h) : (p j).diff (key p d r j) + r.2 j = (r.1 j:ℤ) :=
    diff_lab (get_left hr j) (get_right hr j)
  simp only [recipe,models,incidence,hp,ite_true,Pi.zero_apply,zero_mul,neg_zero,
    show e 0 = 1 by simp [e],mul_one,hd,prod_mul_distrib,wave_product,unitFee]

theorem recipe_zero (μ : Fin h → ℕ → ℝ) (z : Lab h) (y : D h)
    (hy : y ∉ (fiber p d z).image Prod.snd) (i : ℕ) :
    recipe (models p d μ) b 0 i z y = 0 := by
  rw [snd_image,Fintype.mem_piFinset] at hy
  push Not at hy
  obtain ⟨j,hj⟩ := hy
  refine prod_eq_zero (mem_univ j) ?_
  simp [models,incidence,hj]

theorem recipe_sum (μ : Fin h → ℕ → ℝ) (z : Lab h)
    (G : ℕ → ℂ) (i : ℕ) :
    ∑ y ∈ Y (models p d μ),
      recipe (models p d μ) b 0 i z y * (conj (G (vals b y))) =
    ∑ r ∈ fiber p d z, unitFee p d z * e (-((i:ℝ) * vals b r.1 / ↑(b^h:ℕ))) *
      conj (G (vals b r.2)) := by
  have hs : (fiber p d z).image Prod.snd ⊆ Y (models p d μ) := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (mem_filter.mp hr).1).2
  rw [← sum_subset hs (fun y _ hy => by rw [recipe_zero μ z y hy,zero_mul]),
    sum_image snd_inj]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr,hz⟩ := mem_filter.mp hr
  rw [← hz,recipe_val μ r hr]

theorem action_val (hb : 0 < b) (hp : ∀ j, (p j).Good b) (μ : Fin h → ℕ → ℝ)
    (F G : ℕ → ℂ) (z : Lab h) :
    action (models p d μ) b 0 (ft (b^h) F) (fun y => conj (G (vals b y))) z =
    unitFee p d z * blockSum p b d F G z := by
  rw [action]
  simp_rw [mul_left_comm (recipe ..) (ft ..), ← mul_sum,recipe_sum]
  simp only [mul_sum]
  rw [sum_comm]
  unfold blockSum
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [invFt (pow_pos hb _) (digit_lt r.1 fun j =>
    (p j).left_lt b (hp j) (get_left (mem_filter.mp hr).1 j)) F]
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

variable {r : ℝ} {μ : Fin h → ℕ → ℝ}

theorem incidence_bound (hb : 0 < b) (hp : ∀ j, (p j).Good b)
    (hr : 0 < r) (hm : ∀ j, (incidence (p j) d (μ j)).gain b r)
    {M : ℝ} (F G : ℕ → ℂ) (hG : ∀ x ∈ range (b^h), ‖G x‖ ≤ M) :
    energy p b d F G ≤ size r (b^h) (fun i => ‖ft (b^h) F i‖^2) *
      ((∏ j, ∑ y ∈ (p j).right, μ j y) * M^2) := by
  have hh := amplify hb hr (models p d μ) hm 0 (ft (b^h) F) (fun y => conj (G (vals b y)))
  rw [show Z (models p d μ) = (box p).image (key p d) from allLabels_eq p d] at hh
  simp only [action_val hb hp,norm_mul,mul_pow,unitFee_sq,Complex.norm_conj] at hh
  apply le_trans hh
  apply mul_le_mul_of_nonneg_left _ (size_nonneg _ _ _ (fun _ => sq_nonneg _))
  rw [prod_univ_sum, sum_mul]
  apply sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hG _ (mem_range.mpr (digit_lt y fun j =>
      (p j).right_lt b (hp j) (Fintype.mem_piFinset.mp hy j)))) 2)
    (weight_nonneg (models p d μ) hm y hy)

end
end DigitCover.Op

namespace DigitCover
noncomputable section
open Finset
open scoped ComplexConjugate

variable {β : Type} {h b d q : ℕ} {c : Fin h → Channel β} {p : Board h}

def digitsG (b : ℕ) (G : ℕ → ℂ) (y : D h) := conj (G (vals b y))

def combo (p : Board h) (b d : ℕ) (c : Fin h → Channel β)
    (i : ℕ) (z : Lab h) (y : D h) :=
  ∑ k ∈ dest (ks c p b d), packet b (ks c p b d) i z k * packet b (gs c p) i y k

theorem combo_eq (hc : ∀ j, (c j).Admissible (p j) b d q)
    (i : ℕ) (z : Lab h) (y : D h) (hz : z ∈ allLabels p d) (hy : y ∈ domain₂ p) :
    combo p b d c i z y =
      if ∀ j, y j ∈ (p j).pieces d (z j)
      then ∏ j, wave b h j i ((p j).diff (z j) + y j) else 0 := by
  let H (j : Fin h) := wave b h j i ((p j).diff (z j) + y j)
  have hh (j : Fin h) :
      (∑ k ∈ (c j).slots, (wave b h j i ((p j).diff (z j)) * (c j).a (z j) k) *
        (wave b h j i (y j) * (c j).g (y j) k)) =
          if y j ∈ (p j).pieces d (z j) then H j else 0 := by
    simp_rw [mul_mul_mul_comm (wave b h j i ((p j).diff (z j))) _ (wave b h j i (y j)) _]
    rw [wave_sum,← mul_sum,(hc j).exact_value _ (Fintype.mem_piFinset.mp hz j) _
      (Fintype.mem_piFinset.mp hy j)]
    simp [H,mul_ite]
  simp only [combo,packet,← prod_mul_distrib]
  change (∑ k ∈ Fintype.piFinset (fun j => (c j).slots), ∏ j,
    (wave b h j i ((p j).diff (z j)) * (c j).a (z j) (k j)) *
      (wave b h j i (y j) * (c j).g (y j) (k j))) = _
  rw [← prod_univ_sum (fun j => (c j).slots)
    (fun j k => (wave b h j i ((p j).diff (z j)) * (c j).a (z j) k) *
        (wave b h j i (y j) * (c j).g (y j) k))]
  simp only [hh,prod_ite_zero,mem_univ,true_implies]
  rfl

theorem response_combo (hc : ∀ j, (c j).Admissible (p j) b d q)
    (G : ℕ → ℂ) (A : Lab h → ℂ) (i : ℕ) :
    response p b d G A i =
      ∑ z ∈ allLabels p d, ∑ y ∈ domain₂ p,
        (A z * digitsG b G y) * combo p b d c i z y := by
  let H := fun (z : Lab h) (y : D h) =>
    (A z * digitsG b G y) * ∏ j, wave b h j i ((p j).diff (z j) + y j)
  refine Eq.trans ?_ ((reindex p d H).trans ?_)
  · apply sum_congr rfl
    intro r hr
    have he (j : Fin h) :
        (p j).diff (key p d r j) + r.2 j = (r.1 j:ℤ) :=
      diff_lab (get_left hr j) (get_right hr j)
    simp only [H,he,wave_product,digitsG]
    ring
  · apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro y hy
    rw [combo_eq hc i z y hz hy]
    simp [H,mul_ite]

theorem response_emit (hc : ∀ j, (c j).Admissible (p j) b d q)
    (G : ℕ → ℂ) (A : Lab h → ℂ) (i : ℕ) :
    response p b d G A i =
    ∑ k ∈ dest (ks c p b d), emit b (ks c p b d) A i k *
      emit b (gs c p) (digitsG b G) i k := by
  rw [response_combo hc G A i]
  simp only [combo, emit, mul_sum, sum_mul]
  symm
  rw [sum_comm, sum_comm (s:=allLabels p d)]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro k _
  ring

def powerOut (b : ℕ) {α : Type} (s : Fin h → Stage α β)
    (F : (Fin h → α) → ℂ) (i : ℕ) :=
  ∑ k ∈ dest s, ‖emit b s F i k‖^2

theorem powerOut_nonneg (b : ℕ) {α : Type} (s : Fin h → Stage α β)
    (F : (Fin h → α) → ℂ) (i : ℕ) : 0 ≤ powerOut b s F i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem response_le (hc : ∀ j, (c j).Admissible (p j) b d q)
    (G : ℕ → ℂ) (A : Lab h → ℂ) (i : ℕ) :
    ‖response p b d G A i‖^2 ≤
      powerOut b (gs c p) (digitsG b G) i * powerOut b (ks c p b d) A i := by
  rw [response_emit hc G A i, mul_comm]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq (dest (ks c p b d))
    (fun k => ‖emit b (ks c p b d) A i k‖)
    (fun k => ‖emit b (gs c p) (digitsG b G) i k‖)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset

variable {β : Type} {h b d q : ℕ} {c : Fin h → Channel β} {p : Board h}

def expense (c : Channel β) (p : Site) :=
  ∑ i ∈ p.right, c.μ i

theorem key_cost (hb : 0 < b) (hc : ∀ j, (c j).Admissible (p j) b d q)
    (A : Lab h → ℂ) :
    ∑ i ∈ range (b^h), powerOut b (ks c p b d) A i ≤ (b:ℝ)^h * mass p d A := by
  have hh := scalar_bound hb (ks c p b d) (fun i => (hc i).key_ok) A
  rw [show src (ks c p b d) = (box p).image (key p d) from allLabels_eq _ _] at hh
  simpa only [mass,powerOut,pow_one,ks_fee,mul_assoc,← mul_sum] using hh

theorem point_cost {G : ℕ → ℂ} {M : ℝ} (hb : 0 < b)
    (hp : ∀ j, (p j).Good b) (hc : ∀ j, (c j).Admissible (p j) b d q)
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ M) :
    ∑ i ∈ range (b^h), powerOut b (gs c p) (digitsG b G) i ^ q ≤
      (∏ j, expense (c j) (p j)) * (M^2)^q := by
  apply (scalar_bound hb (gs c p) (fun i => (hc i).point_ok) (digitsG b G)).trans
  unfold expense
  rw [prod_univ_sum, sum_mul]
  apply sum_le_sum
  intro x hx
  have hlt := digit_lt x (b:=b) fun j =>
    (p j).right_lt b (hp j) (Fintype.mem_piFinset.mp hx j)
  have hG : ‖digitsG b G x‖ ≤ M := by
    rw [digitsG,Complex.norm_conj]
    exact hg _ (mem_range.mpr hlt)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hG 2) q)
    (fee_nonneg (gs c p) (fun j => (hc j).point_ok) hx)

theorem energy_bound (hb : 0 < b) (hp : ∀ j, (p j).Good b) (hc : ∀ j, (c j).Admissible (p j) b d q) (F G : ℕ → ℂ) :
    energy p b d F G ≤ (∑ i ∈ range (b^h), ‖ft (b^h) F i‖^2 *
      powerOut b (gs c p) (digitsG b G) i) * (b:ℝ)^h := by
  refine dual_energy hp hb _ _ (by positivity) (fun _ _ => powerOut_nonneg ..) ?_
  intro A
  exact ⟨powerOut b (ks c p b d) A,fun _ _ => powerOut_nonneg ..,
    fun i _ => response_le hc G A i, key_cost hb hc A⟩

theorem energy_pow {k : ℕ} (hb : 0 < b)
    (hp : ∀ j, (p j).Good b) (hc : ∀ j, (c j).Admissible (p j) b d (k+1))
    {F G : ℕ → ℂ} {L B M : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ L)
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B)
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ M) :
    energy p b d F G ^ (k+1) ≤
      B^k * (L^2 * ((∏ j, expense (c j) (p j)) * (M^2)^(k+1))) * ((b:ℝ)^h)^(k+1) := by
  apply (pow_le_pow_left₀ (energy_nonneg ..) (energy_bound hb hp hc F G) (k+1)).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (concentrate (pow_pos hb _) F _ k (fun _ _ => powerOut_nonneg ..) hm h₂).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (point_cost hb hp hc hg) (sq_nonneg _)) (pow_nonneg hB _)

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset Real
variable {β : Type} {h b d q : ℕ} {c : Fin h → Channel β} {p : Board h}

def tariff (b q : ℕ) (c : Channel β) (p : Site) :=
  (b:ℝ)^q * expense c p ≤ ((p.left.card:ℝ) * p.right.card)^q *
    ((b:ℝ)^(484/1000:ℝ) * (if p.pin then (b:ℝ)^(q+1) else 1))

theorem expense_nonneg {u : Site} {a : Channel β} (hc : a.Admissible u b d q) :
    0 ≤ expense a u := sum_nonneg (fun i hi => hc.point_ok.1 i hi)

theorem all_tariffs (hc : ∀ j, (c j).Admissible (p j) b d q)
    (ht : ∀ j, tariff b q (c j) (p j)) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U) :
    ((b:ℝ)^h)^q * (∏ j, expense (c j) (p j)) ≤
      ((box p).card:ℝ)^q * ((b:ℝ)^(484/1000:ℝ))^h * ((b:ℝ)^(q+1))^U.card := by
  have he := prod_le_prod₀ (s := univ) (fun j _ =>
    mul_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^q) (expense_nonneg (hc j))) (fun j _ => ht j)
  have hr : (∏ j, if (p j).pin then (b:ℝ)^(q+1) else 1) = ((b:ℝ)^(q+1))^U.card := by
    have e : univ.filter (fun j => (p j).pin = true) = U := by ext; simp [hf]
    rw [prod_ite, e, prod_const, prod_const_one,mul_one]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_mul_distrib,hr,
    prod_const,card_univ,Fintype.card_fin,prod_pow,prod_mul_distrib] at he
  rw [box,card_product,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_prod,pow_right_comm (b:ℝ) h q, mul_assoc]
  exact he

theorem gain_tariff {k u : ℕ} (hb : 100 ≤ b) (hu : u ≤ h/20000) (hk : k ≤ 14) :
    let X := ((b^h:ℕ):ℝ)
    (X^(1/50000:ℝ))^k * (X^(-(243/1000:ℝ)))^2 *
      ((X^(1/50000:ℝ))^2)^(k+1) * ((b:ℝ)^(484/1000:ℝ))^h * ((b:ℝ)^(k+1+1))^u ≤
      (exp (-(1/20000:ℝ)*h))^(k+1) := by
  intro X
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast (show 64 ≤ b by omega)
  have hpos : 0 < (b:ℝ) := by linarith
  have hl : 4 ≤ log b := by
    have e := log_le_log (by norm_num : (0:ℝ)<64) hb'
    rw [show (64:ℝ)=2^6 by norm_num, log_pow] at e
    push_cast at e
    linarith only [e,log_two_gt_d9]
  have hu' : (u:ℝ) * 20000 ≤ h := by exact_mod_cast (show u*20000 ≤ h by omega)
  have hk' : (k:ℝ) ≤ 14 := by exact_mod_cast hk
  have hv : (k:ℝ)*h ≤ 14*h := mul_le_mul_of_nonneg_right hk' (by positivity)
  have hw : (k:ℝ)*u ≤ 14*u := mul_le_mul_of_nonneg_right hk' (by positivity)
  unfold X
  rw [Nat.cast_pow,← rpow_natCast_mul hpos.le,← rpow_natCast_mul hpos.le,
    ← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,
    ← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le, ← pow_mul,
    ← rpow_natCast (b:ℝ) ((k+1+1)*u),← rpow_add hpos,← rpow_add hpos,
    ← rpow_add hpos,← rpow_add hpos, rpow_def_of_pos hpos,← exp_nat_mul,exp_le_exp]
  push_cast
  have hv' := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ log b)
  have hw' := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ log b)
  have hu'' := mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ log b)
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h)
  linarith only [hv',hw',hu'',hl',hv,Nat.cast_nonneg (α:=ℝ) h]

end
end DigitCover

namespace DigitCover
noncomputable section
open Finset Real

variable {β : Type} {h b d k : ℕ} {c : Fin h → Channel β} {p : Board h}

theorem combine_prices {R E a J M V L X B S : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (he : E^(k+1) ≤ (B*M)^k * (L^2 * (a * ((B*M)^2)^(k+1))) * X^(k+1))
    (ha : X^(k+1)*a ≤ R^(k+1) * J * V)
    (hg : M^k * L^2 * (M^2)^(k+1) * J * V ≤ S^(k+1)) :
    E^(k+1) ≤ (R*((1+B)^3 * S))^(k+1) := by
  have hB' : B^k * (B^2)^(k+1) ≤ ((1+B)^3)^(k+1) := by
    rw [← pow_mul,← pow_add,← pow_mul]
    exact (pow_le_pow_left₀ hB.le (show B ≤ 1+B by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  calc
    _ ≤ _ := he
    _ = (X^(k+1)*a) * (M^k * L^2 * (M^2)^(k+1)) * (B^k * (B^2)^(k+1)) := by
      simp only [mul_pow]
      ring
    _ ≤ (R^(k+1) * J * V) * (M^k * L^2 * (M^2)^(k+1)) * (B^k * (B^2)^(k+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    _ = (M^k * L^2 * (M^2)^(k+1) * J * V) * R^(k+1) * (B^k * (B^2)^(k+1)) := by ring
    _ ≤ S^(k+1) * R^(k+1) * ((1+B)^3)^(k+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hg (by positivity)) hB' (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow]; ring

theorem channel_bound {B : ℝ} (hB : 0 < B) (hb : 100 ≤ b) (hk : k ≤ 14)
    (hp : ∀ j, (p j).Good b) (hc : ∀ j, (c j).Admissible (p j) b d (k+1))
    (ht : ∀ j, tariff b (k+1) (c j) (p j)) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U) (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ)) :
    output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  have hh := combine_prices hB (Nat.cast_nonneg (α:=ℝ) (box p).card) (exp_pos _).le
    (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (b^h)) (1/50000:ℝ))
    (energy_pow (by omega : 0 < b) hp hc (by positivity) hm h₂ hg)
    (all_tariffs hc ht U hf) (gain_tariff hb hu hk)
  rcases (Nat.cast_nonneg (α:=ℝ) (box p).card).eq_or_lt with he|he
  · rw [output,← he,inv_zero,zero_mul]
    positivity
  rw [output,inv_mul_le_iff₀ he]
  exact (pow_le_pow_iff_left₀ (energy_nonneg ..) (by positivity) (Nat.succ_ne_zero k)).mp hh

end
end DigitCover
