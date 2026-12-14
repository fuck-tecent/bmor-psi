import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangSetup
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangContinuous
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProducts
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangDistribution

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveS2SecondCutoffBaseLower/Weights.lean at acd786e73c02e7cfeba4e7cda998230a839c7413.
Rebased on the common S1 lemmas for the switched and unswitched sums.
The repeated modules of the other Wang packages are avoided, and the
wider spectral ranges have their own namespaces.
-/

section

/-! Ordinary lower Rosser weights for the second cutoff. The seed
correction uses a shorter upper sieve, with total exponent .49. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open ArithmeticFunction (vonMangoldt)

def z : ℝ := 31/200

def Q (η : ℝ) (N : ℕ) : Finset ℕ := band η z N

def level (d : ℝ) (N : ℕ) := ⌊(N:ℝ)^d⌋₊

def lo (d η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (Q η N) (level d N) false

def hi (η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (Q η N) (level (49/100) N) true

def weight (η : ℝ) (N : ℕ) (aL aU L : ArithmeticFunction ℝ) :=
  presievedLower aL aU L (hi η N)

def rate (d : ℝ) : ℝ := 4/d * Real.log (d/z-1)

def sifted (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * sieveSetIndicator (primeSet z N) (N-n)

def goal : ℝ := 215509262438483/31000000000000

def SiftedLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (goal-ε)*base N ≤ sifted N

end WangS2
end

end

section

/-! A numerical interface between lower Rosser profiles and the
four factors of the distribution theorem. The first coordinate
includes the upper bound for the small-prime seed. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass term acc)
open Goldbach.Dyadic2k.HighModulus (hbSplit)

abbrev Gate := ℝ → ℝ → ℝ → ℝ → ℝ → Prop

def hybrid (ν q x y u : ℝ) : Prop :=
  (x + y/2 ≤ 49997/100000 - ν ∨ x = 0 ∧ y = 0) ∧
    u + y/2 ≤ 8305/100000 ∧ q+x+y+u ≤ 58250/100000

structure Profile {α : Type*} (A : ℝ) (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ z
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ A
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ A

def Packed {α : Type*} (G : Gate) (v : α → ℝ) (xs : List α) (ν : ℝ) : Prop :=
  ∃ q x y u : List α, xs.Perm (q++x++y++u) ∧
    mass v q + 1/100000 ≤ hbSplit ν ∧
    mass v x + mass v y + mass v u ≤ WangS7.span ν ∧
    G ν (mass v q + 1/100000) (mass v x) (mass v y) (mass v u)

def Geometry (d : ℝ) (G : Gate) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ) (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    Profile (d+1/100000) v (List.finRange r) →
    49998/100000 ≤ mass v (List.finRange r) → Packed G v (List.finRange r) ν

def Fits (k : ℕ) (x : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n, f n ≠ 0 → 0 < n ∧ (n:ℝ) ≤ (2^k:ℝ)^x

def Realizes (shape : WangS7.Shape) (G : Gate) (k : ℕ) : Prop :=
  ∀ ν q x y u, G ν q x y u → ∀ f W T U,
    Fits k q f → Fits k x W → Fits k y T → Fits k u U →
    shape (2^k) ν f W T U

end WangS2.Bins
end

end

section

/-! Numerical budget for both available spectral bounds. After
collecting the terms in the second bound, the coefficient of the
left logarithm is positive, so individual upper bounds suffice. -/
noncomputable section
namespace WangS2.Bins
open Goldbach.Dyadic2k.HighModulus Filter

def wideGate : Gate := fun ν q x y u =>
  (2*x+y ≤ 1-2*ν-6/100000 ∨ x=0 ∧ y=0) ∧
  (u+y/2 ≤ 8305/100000 ∨
    (u+y/2 ≤ 12400/100000 ∧
      u+y/2 + 2*(q+x+y+u) - 1 + 3/2*(ν-q) ≤ 24886/100000)) ∧
  q+x+y+u ≤ 58250/100000

variable {k n : ℕ} {x : ℝ} {f : ℕ → ℝ}

theorem Fits.log_bound (h : Fits k x f) (hk : 0 < k) (hn : f n ≠ 0) :
    r6Log (2^k) n ≤ x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (h n hn).1
  have hh : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have ht := Real.log_le_log hp (h n hn).2
  rw [Real.log_rpow (by positivity)] at ht
  rw [r6Log,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_iff₀ (Real.log_pos hh)).mpr ht

theorem Fits.unit (h : Fits k 0 f) (hn : f n ≠ 0) : n = 1 := by
  obtain ⟨hp,hu⟩ := h n hn
  rw [Real.rpow_zero] at hu
  exact le_antisymm (by exact_mod_cast hu) hp

theorem wide_realizes (hk : 0 < k) : Realizes WangS7.hybridShape wideGate k := by
  intro ν q x y u hg f W T U hf hw ht hu i a b c hi ha hb hc
  obtain ⟨hl,hr,hc'⟩ := hg
  have h₁ := hf.log_bound hk hi
  have h₂ := hw.log_bound hk ha
  have h₃ := ht.log_bound hk hb
  have h₄ := hu.log_bound hk hc
  refine ⟨?_,?_,by linarith only [h₁,h₂,h₃,h₄,hc']⟩
  · rcases hl with hl | ⟨rfl,rfl⟩
    · exact Or.inl (by linarith only [hl,h₂,h₃])
    exact Or.inr ⟨hw.unit ha,ht.unit hb⟩
  rcases hr with hr | ⟨hr,hs⟩
  · exact Or.inl (by linarith only [hr,h₃,h₄])
  exact Or.inr ⟨by linarith only [hr,h₃,h₄],by linarith only [hs,h₁,h₂,h₃,h₄]⟩

theorem eventual_wide : ∀ᶠ k : ℕ in atTop, Realizes WangS7.hybridShape wideGate k :=
  (eventually_gt_atTop 0).mono fun _ hk => wide_realizes hk

end WangS2.Bins
end

end

section

/-! Convert the four numerical colours into a decomposition of the
Fourier summands. The distribution shape remains a parameter. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass)
open WangS4.Pack
open WangS7 (Shape FourPlan APFactor FourChoice conv3)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k : ℕ} {x ν : ℝ} {f seed : ArithmeticFunction ℂ} {G : Gate} {sh : Shape}

structure Placed (sh : Shape) (M k : ℕ) (ν : ℝ) (f W T U : ArithmeticFunction ℂ) : Prop where
  α : Bounded M f
  w : Bounded M W
  t : Bounded M T
  u : Bounded M U
  left : Length k (hbSplit ν) f
  roughW : Rough k W
  roughT : Rough k T
  roughU : Rough k U
  size : ∀ a b c, W a ≠ 0 → T b ≠ 0 → U c ≠ 0 →
    ((a*(b*c):ℕ):ℝ) ≤ (2^k:ℝ)^WangS7.span ν
  shape : ∀ i j l m, sh (2^k) ν (coord i f) (coord j W) (coord l T) (coord m U)

theorem fits_coord (h : Length k x f) (i : Bool) : Fits k x (coord i f) := by
  intro n hn
  have hf := coord_zero i hn
  exact ⟨Nat.pos_of_ne_zero (fun he => hf (by simp [he])),h n hf⟩

theorem place {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    (hsh : Realizes sh G k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (1/100000) seed) (hp : Packed G v xs ν) :
    ∃ f W T U : ArithmeticFunction ℂ, Placed sh (xs.length+2) k ν f W T U ∧
      f * (W*(T*U)) = seed * (xs.map g).prod := by
  obtain ⟨q,w,t,u,he,ha,hb,hcase⟩ := hp
  let F := seed * (q.map g).prod
  let W := (w.map g).prod
  let T := (t.map g).prod
  let U := (u.map g).prod
  have hlen : q.length + w.length + t.length + u.length = xs.length := by
    simpa [add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+2) F := by
    have ht : Bounded (1+q.length+1) F :=
      convolution_norm_le_divisors_pow hs (hg.bound_list q)
    exact ht.mono (by omega)
  have hf' : Length k (mass v q + 1/100000) F := by
    rw [add_comm]
    exact hl.mul (hg.length_list q)
  have hw : Length k (mass v w) W := hg.length_list w
  have ht : Length k (mass v t) T := hg.length_list t
  have hu : Length k (mass v u) U := hg.length_list u
  refine ⟨F,W,T,U,⟨hf,(hg.bound_list w).mono (by omega),
    (hg.bound_list t).mono (by omega),(hg.bound_list u).mono (by omega),
    hf'.mono ha,hg.rough_list w,hg.rough_list t,hg.rough_list u,?_,?_⟩,?_⟩
  · intro i j l hi hj hl'
    exact (size_mul (hw i hi) (size_mul (ht j hj) (hu l hl'))).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (by rwa [← add_assoc]))
  · exact fun i j l m => hsh _ _ _ _ _ hcase _ _ _ _
      (fits_coord hf' i) (fits_coord hw j) (fits_coord ht l) (fits_coord hu m)
  · have hh := (he.map g).prod_eq
    simp only [List.map_append,List.prod_append] at hh
    unfold F W T U
    rw [hh]
    simp only [mul_assoc]

end WangS2.Bins
end

end

section

/-! Splitting the real parts of four complex arithmetic functions.
Derived from the Wang S7 real expansion and the Wang S4 Fourier
decomposition, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS4.Pack
open WangS7 (Shape FourPlan APFactor FourChoice conv3 PrimeSupport)

variable {sh : Shape}

abbrev Bits := Bool × WangS4.Pack.Choice

def signed4 (v : Bits) (z : ℂ) := signed v.2 (z * WangS4.Pack.unit v.1)

theorem real_four (z a b c d : ℂ) :
    (z * (a * (b*(c*d)))).re =
      ∑ v : Bits, signed4 v z *
        (comp v.1 a * (comp v.2.1 b * (comp v.2.2.1 c * comp v.2.2.2 d))) := by
  unfold Bits
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold signed4
  have h (i : Bool) :
      (∑ v : WangS4.Pack.Choice, signed v (z * WangS4.Pack.unit i) *
        (comp i a * (comp v.1 b * (comp v.2.1 c * comp v.2.2 d)))) =
      comp i a * ((z * WangS4.Pack.unit i) * (b*(c*d))).re := by
    rw [real_triple,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,h]
  simp [comp,WangS4.Pack.unit,Complex.mul_re,Complex.mul_im]
  ring

theorem signed4_le (v : Bits) (z : ℂ) : |signed4 v z| ≤ ‖z‖ := by
  refine (signed_le _ _).trans_eq ?_
  rw [norm_mul]
  cases h : v.1 <;> simp [WangS4.Pack.unit]

variable {k M J : ℕ} {ν : ℝ} {f W T U : ArithmeticFunction ℂ}

def right (v : Bits) (W T U : ArithmeticFunction ℂ) : ℕ → ℝ :=
  conv3 (coord v.2.1 W) (coord v.2.2.1 T) (coord v.2.2.2 U)

theorem conv4_coord (v : Bits) (z : ℂ) (n : ℕ) :
    signed4 v z * divisorConvolution (coord v.1 f) (right v W T U) n =
    ∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors, ∑ c ∈ (n/a/b).divisors,
      signed4 v z * (comp v.1 (f a) *
        (comp v.2.1 (W b) * (comp v.2.2.1 (T c) * comp v.2.2.2 (U (n/a/b/c))))) := by
  simp only [divisorConvolution,right,conv3,coord,mul_sum]
  rfl

theorem real_coord (z : ℂ) (n : ℕ) :
    (z * (f*(W*(T*U))) n).re =
      ∑ v : Bits, signed4 v z * divisorConvolution (coord v.1 f) (right v W T U) n := by
  simp_rw [conv4_coord]
  rw [convolution_apply,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  exact sum_congr rfl fun c _ => real_four _ _ _ _ _

theorem real_plan (h : Placed sh M k ν f W T U) (hM : M ≤ J) (v : Bits) :
    FourPlan sh (2^k) J ν (coord v.1 f) (coord v.2.1 W) (coord v.2.2.1 T)
      (coord v.2.2.2 U) := by
  refine ⟨h.shape _ _ _ _, fun n => ⟨coord_le _ (h.w.mono hM) n,coord_le _ (h.t.mono hM) n,
      coord_le _ (h.u.mono hM) n⟩,?_⟩
  intro a b c ha hb hc
  have hw := coord_zero _ ha
  have ht := coord_zero _ hb
  have hu := coord_zero _ hc
  exact ⟨PrimeSupport.mul (h.roughW _ hw) (PrimeSupport.mul (h.roughT _ ht) (h.roughU _ hu)),
    by simpa using h.size a b c hw ht hu⟩

theorem real_pair (h : Placed sh M k ν f W T U) (hJ : M+M+1+(M+M+1)+1 ≤ J) (v : Bits) :
    APFactor J k ν (coord v.1 f) (right v W T U) ∧
    FourChoice sh (2^k) J ν (coord v.1 f) (right v W T U) := by
  have hM : M ≤ J := by omega
  have hp := real_plan h hM v
  have hr (n : ℕ) : |right v W T U n| ≤ (n.divisors.card:ℝ)^J := by
    have hs (m : ℕ) := convolution_abs_le_divisors_pow
      (coord_le v.2.2.1 h.t) (coord_le v.2.2.2 h.u) m
    have ht := convolution_abs_le_divisors_pow (coord_le v.2.1 h.w) hs n
    have he : right v W T U n =
        (coord v.2.1 W * (coord v.2.2.1 T * coord v.2.2.2 U)) n := by
      simp only [right,conv3,divisorConvolution,convolution_apply]
    rw [he]
    by_cases hn : n = 0
    · subst n; simp
    have hc : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    exact ht.trans (pow_le_pow_right₀ hc (by omega))
  refine ⟨⟨fun n => ⟨coord_le _ (h.α.mono hM) n,hr n⟩,?_⟩,_,_,_,hp,rfl⟩
  intro n
  constructor
  · intro he
    by_contra hn
    exact he.not_ge (Nat.le_floor (by simpa using h.left _ (coord_zero _ hn)))
  · intro he
    by_contra hn
    exact he.not_ge (Nat.le_floor (hp.right hn).2)

end WangS2.Bins
end

end

section

/-! Join real Fourier packets whose coefficients agree on the high
moduli. Adapted from the Wang S7 packet calculus, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (mass)
open WangS4.Pack
open WangS7 (APFactor FourChoice Shape r7Above)

def Expansion (sh : Shape) (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ FourChoice sh (2^k) J ν (α i) (β i)) ∧
    ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {sh : Shape} {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ FourChoice sh (2^k) J ν (α i) (β i))
    (he : ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    Expansion sh k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r hr
  exact (he r hr).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem Expansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, Expansion sh k J ν (a i) (d i)) :
    Expansion sh k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply Expansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r hr
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r hr

theorem Expansion.transfer (h : Expansion sh k J ν c C) (hle : C ≤ C')
    (he : ∀ n ∈ r7Above (49999/100000) k, c' n = c n) : Expansion sh k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n hn => (he n hn).trans (heq n hn)⟩

theorem Expansion.scale (h : Expansion sh k J ν c C) (s : ℝ) (hs : |s| = 1) :
    Expansion sh k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r hr
  simp only [heq r hr,mul_sum,mul_assoc]

theorem Expansion.vanish (hC : 0 ≤ C) (hz : ∀ n ∈ r7Above (49999/100000) k, c n = 0) :
    Expansion sh k J ν c C := by
  refine ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,by simpa using hC,fun i => Fin.elim0 i,?_⟩
  intro n hn
  simp [hz _ hn]

theorem packet {M : ℕ} {f W T U : ArithmeticFunction ℂ}
    (h : Placed sh M k ν f W T U) (hJ : M+M+1+(M+M+1)+1 ≤ J) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * (f*(W*(T*U))) n).re) (16*‖z‖) := by
  refine Expansion.mk (fun v : Bits => signed4 v z) (fun v => coord v.1 f)
    (fun v => right v W T U) ?_ (real_pair h hJ) (fun n _ => real_coord z n)
  refine (sum_le_sum (fun i _ => signed4_le i z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Bits,WangS4.Pack.Choice,Fintype.card_prod]

theorem quiet {m : ℝ} {f : ArithmeticFunction ℂ} (hf : Length k m f)
    (hm : m ≤ 49999/100000) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * f n).re) (16*‖z‖) := by
  refine Expansion.vanish (by positivity) ?_
  intro n hn
  have hl := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have he : f n = 0 := by
    by_contra hb
    exact hl.not_ge (Nat.le_floor (by simpa using hf.mono hm n hb))
  simp [he]

def Allowed {ι : Type*} (G : Gate) (v : ι → ℝ) (xs : List ι) (ν : ℝ) :=
  49998/100000 ≤ mass v xs → Packed G v xs ν

theorem allocated {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    {seed : ArithmeticFunction ℂ} {G : Gate} (hsh : Realizes sh G k)
    (hg : Rows k v g) (hs : Bounded 1 seed) (hl : Length k (1/100000) seed)
    (hp : Allowed G v xs ν) (hJ : 4*(xs.length+2)+3 ≤ J) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * (seed * (xs.map g).prod) n).re) (16*‖z‖) := by
  by_cases hθ : 49998/100000 ≤ mass v xs
  · obtain ⟨f,W,T,U,h,he⟩ := place hsh hg hs hl (hp hθ)
    rw [← he]
    exact packet h (by omega) z
  exact quiet (hl.mul (hg.length_list xs)) (by linarith only [hθ]) z

end WangS2.Bins
end

end

section

/-! A uniform polynomial cost for all retained lower-sieve profiles.
The estimates for the seed and the dyadic cutoff are from the
Wang S4 budget calculation, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS4.Pack
open WangS7 (Shape FlexSplit FourChoice)

def fee (R k : ℕ) := ∑ r : Fin (R+1), 16 * rosserExpansionCost (2^k) r.val

theorem fee_le (R : ℕ) :
    ∃ J : ℕ, 4*(R+2)+3 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      fee R k ≤ (1+(k:ℝ))^J := by
  obtain ⟨j,_,h⟩ := block_cost R
  refine ⟨max (4*(R+2)+3) (j+1),le_max_left ..,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk hk'
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  rw [fee,← mul_sum]
  calc
    _ = 2*(8*(∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val)) := by ring
    _ ≤ 2*(1+(k:ℝ))^j := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ ≤ (1+(k:ℝ))^(j+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (le_max_right ..)

end WangS2.Bins
end
end
