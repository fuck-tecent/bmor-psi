import Conjectures.Goldbach.BuchstabD1aMultibandL1.LocalDistribution
/- Adapted from Goldbach-Proofs contributors, PortWangSieveS3SingleMarkUpperPremise, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins

def Fits (k : ℕ) (x : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n, f n ≠ 0 → 0 < n ∧ (n:ℝ) ≤ (2^k:ℝ)^x
open WangS1.Split (mass)
open WangS1.Split
open WangS7 (Shape FourPlan APFactor FourChoice conv3)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k : ℕ} {x ν : ℝ} {f seed : ArithmeticFunction ℂ} {sh : Shape}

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

end WangS2.Bins
end
section
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split
open WangS7 (Shape FourPlan APFactor FourChoice conv3 PrimeSupport)

variable {sh : Shape}

abbrev Bits := Bool × WangS1.Split.Choice

def signed4 (v : Bits) (z : ℂ) := signed v.2 (z * WangS1.Split.unit v.1)

theorem real_four (z a b c d : ℂ) :
    (z * (a * (b*(c*d)))).re =
      ∑ v : Bits, signed4 v z *
        (comp v.1 a * (comp v.2.1 b * (comp v.2.2.1 c * comp v.2.2.2 d))) := by
  unfold Bits
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold signed4
  have h (i : Bool) :
      (∑ v : WangS1.Split.Choice, signed v (z * WangS1.Split.unit i) *
        (comp i a * (comp v.1 b * (comp v.2.1 c * comp v.2.2 d)))) =
      comp i a * ((z * WangS1.Split.unit i) * (b*(c*d))).re := by
    rw [real_triple,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,h]
  simp [comp,WangS1.Split.unit,Complex.mul_re,Complex.mul_im]
  ring

theorem signed4_le (v : Bits) (z : ℂ) : |signed4 v z| ≤ ‖z‖ := by
  refine (signed_le _ _).trans_eq ?_
  rw [norm_mul]
  cases h : v.1 <;> simp [WangS1.Split.unit]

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
open WangS1.Split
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
  norm_num [Bits,WangS1.Split.Choice,Fintype.card_prod]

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

end WangS2.Bins
end
end

namespace WangS3.Geometry
open WangS1.Split
variable {α : Type*}
def Flexible (v : α → ℝ) (xs : List α) (m ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v u + mass v t/2 ≤ 12400/100000 ∧
        mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 + 2*(m+mass v xs) - 1 +
        3/2*(ν-(m+mass v q)) ≤ 24882/100000))
end WangS3.Geometry
noncomputable section
namespace WangS3.Packets
open WangS1.Split (mass mass_append)
open WangS1.Split
open WangS7 (hybridShape)
open WangS2.Bins (Placed fits_coord Fits packet quiet Expansion)
open WangS3.Geometry (Flexible)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k n : ℕ} {x : ℝ} {f : ℕ → ℝ}

theorem fit_log (h : Fits k x f) (hk : 0 < k) (hn : f n ≠ 0) :
    r6Log (2^k) n ≤ x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (h n hn).1
  have hh : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have ht := Real.log_le_log hp (h n hn).2
  rw [Real.log_rpow (by positivity)] at ht
  rw [r6Log,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_iff₀ (Real.log_pos hh)).mpr ht

theorem fit_unit (h : Fits k 0 f) (hn : f n ≠ 0) : n = 1 := by
  obtain ⟨hp,hu⟩ := h n hn
  rw [Real.rpow_zero] at hu
  exact le_antisymm (by exact_mod_cast hu) hp


variable {m ν : ℝ} {seed : ArithmeticFunction ℂ}

private theorem positive {α : Type*} {v : α → ℝ} {xs : List α}
    (h : ∀ p ∈ xs, 0 ≤ v p) : 0 ≤ mass v xs := by
  unfold mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact h p hp

theorem place {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    (hk : 0 < k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (m+1/100000) seed) (hn : ∀ p ∈ xs, 0 ≤ v p)
    (htotal : m + mass v xs ≤ 582495/1000000)
    (hp : Flexible v xs m ν) (hν : ν ≤ 1/2) :
    ∃ f W T U : ArithmeticFunction ℂ, Placed hybridShape (xs.length+2) k ν f W T U ∧
      f * (W*(T*U)) = seed * (xs.map g).prod := by
  obtain ⟨q,w,t,u,he,ha,hb,hcase⟩ := hp
  have hv : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have hh : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (he.map v).sum_eq
    simpa only [mass_append] using hh
  have hw0 : 0 ≤ mass v w := positive fun p h =>
    hn p (he.mem_iff.mpr (by simp [h]))
  have ht0 : 0 ≤ mass v t := positive fun p h =>
    hn p (he.mem_iff.mpr (by simp [h]))
  have hLeft : m + 1/100000 + mass v q ≤ hbSplit ν := by
    unfold hbSplit
    split <;> linarith only [ha]
  have hRight : mass v w + mass v t + mass v u ≤ WangS7.span ν := by
    have hsplit : hbSplit ν ≤ ν := by unfold hbSplit; split <;> linarith
    unfold WangS7.span WangS7.limit
    rcases hcase with hr | hr
    · rcases le_max_iff.mp hb with hb|hb
      · linarith only [hr,hb,hν,hsplit]
      · linarith only [hr,hb,hsplit]
    linarith only [hr.2.1,hsplit]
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
  have hf' : Length k (m + 1/100000 + mass v q) F :=
    hl.mul (hg.length_list q)
  have hw : Length k (mass v w) W := hg.length_list w
  have ht : Length k (mass v t) T := hg.length_list t
  have hu : Length k (mass v u) U := hg.length_list u
  refine ⟨F,W,T,U,⟨hf,(hg.bound_list w).mono (by omega),
    (hg.bound_list t).mono (by omega),(hg.bound_list u).mono (by omega),
    hf'.mono hLeft,hg.rough_list w,hg.rough_list t,hg.rough_list u,?_,?_⟩,?_⟩
  · intro i j l hi hj hl'
    exact (size_mul (hw i hi) (size_mul (ht j hj) (hu l hl'))).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (by rw [← add_assoc]; exact hRight))
  · intro i j l m' n a b c hq ha' hb' hc
    have hf₁ := fits_coord hf' i
    have hw₁ := fits_coord hw j
    have ht₁ := fits_coord ht l
    have hu₁ := fits_coord hu m'
    have h₁ := fit_log hf₁ hk hq
    have h₂ := fit_log hw₁ hk ha'
    have h₃ := fit_log ht₁ hk hb'
    have h₄ := fit_log hu₁ hk hc
    refine ⟨?_,?_,by linarith only [hv,htotal,h₁,h₂,h₃,h₄]⟩
    · rcases le_max_iff.mp hb with hz|hz
      · have hw' : mass v w = 0 := by linarith only [hz,hw0,ht0]
        have ht' : mass v t = 0 := by linarith only [hz,hw0,ht0]
        rw [hw'] at hw₁
        rw [ht'] at ht₁
        exact Or.inr ⟨fit_unit hw₁ ha',fit_unit ht₁ hb'⟩
      exact Or.inl (by linarith only [hz,h₂,h₃])
    rcases hcase with hr | ⟨hr,_,hs'⟩
    · exact Or.inl (by linarith only [hr,h₃,h₄])
    exact Or.inr ⟨by linarith only [hr,h₃,h₄],by linarith only [hv,hs',h₁,h₂,h₃,h₄]⟩
  · have hh := (he.map g).prod_eq
    simp only [List.map_append,List.prod_append] at hh
    unfold F W T U
    rw [hh]
    simp only [mul_assoc]


theorem allocated {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    {J : ℕ} (hk : 0 < k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (m+1/100000) seed) (hn : ∀ p ∈ xs, 0 ≤ v p)
    (htotal : m + mass v xs ≤ 582495/1000000)
    (hp : 49998/100000 ≤ m + mass v xs → Flexible v xs m ν) (hν : ν ≤ 1/2)
    (hJ : 4*(xs.length+2)+3 ≤ J) (z : ℂ) :
    Expansion hybridShape k J ν (fun n => (z * (seed * (xs.map g).prod) n).re) (16*‖z‖) := by
  by_cases hθ : 49998/100000 ≤ m + mass v xs
  · obtain ⟨f,W,T,U,h,he⟩ := place hk hg hs hl hn htotal (hp hθ) hν
    rw [← he]
    exact packet h (by omega) z
  exact quiet (hl.mul (hg.length_list xs)) (by linarith only [hθ]) z

end WangS3.Packets
end
