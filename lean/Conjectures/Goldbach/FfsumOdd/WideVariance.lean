import Conjectures.Goldbach.FfsumOdd.WideSecond

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Norm estimates for a single cross term. High frequencies use the
support of the two-variable sum. Individual frequencies are estimated
after projecting the weight onto the detected residue data.
-/
open scoped ComplexConjugate
variable {B M u v x y z : Poly} {m k a w h r e l : ℕ} {f g : Frequency}
    {S T R : Finset Poly} {W V : Poly → ℝ} {C L : ℝ}

theorem cross_le (hk : B.natDegree+𝓹*M.natDegree+k ≤ h)
    (hr : ∀ z ∈ vectors k, (liveYs B M u v w h f g z).Nonempty → z ∈ R)
    (W V : Poly → ℝ) :
    ‖cross (monicJet B u w) (monicJet B v h) B M k f g W V‖ ≤
      (𝓺:ℝ)^k * (monicJet B u w).card *
        ∑ z ∈ R, ∑ y ∈ liveYs B M u v w h f g z, |W y| * |V (y+jump B M z)| := by
  rw [cross_eq hk,norm_mul,norm_pow,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F (z : Poly) := ∑ y ∈ liveYs B M u v w h f g z, |W y| * |V (y+jump B M z)|
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ((monicJet B u w).card:ℝ) * ∑ z ∈ vectors k, F z) ?_ ?_)
  · rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    refine (norm_sum_le _ _).trans ?_
    unfold F liveYs
    rw [sum_filter,mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hp : packet (monicJet B u w) B M f g y z = 0
    · simp [hp]
    rw [ite_eq_left hp,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,mul_comm ((monicJet B u w).card:ℝ)]
    exact mul_le_mul_of_nonneg_left (packet_le ..) (by positivity)
  have hF (z) : 0 ≤ F z := sum_nonneg fun _ _ => by positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : ∑ z ∈ vectors k, F z = ∑ z ∈ (vectors k) ∩ R, F z := by
    symm
    refine sum_subset inter_subset_left (fun z hz he => ?_)
    have hz' : ¬(liveYs B M u v w h f g z).Nonempty := fun hn =>
      he (mem_inter.mpr ⟨hz,hr z hz hn⟩)
    unfold F
    rw [not_nonempty_iff_eq_empty.mp hz',sum_empty]
  rw [hh]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => hF i

theorem cross_high (hk : B.natDegree+𝓹*M.natDegree+k ≤ h)
    (hr : ∀ z ∈ vectors k, (liveYs B M u v w h f g z).Nonempty → z ∈ R)
    (hc : ∀ z, (liveYs B M u v w h f g z).card ≤ L)
    (hw : ∀ y, |W y| ≤ C) (hv : ∀ y, |V y| ≤ C) :
    ‖cross (monicJet B u w) (monicJet B v h) B M k f g W V‖ ≤
      (𝓺:ℝ)^k * (monicJet B u w).card * (R.card * (L * C^2)) := by
  refine (cross_le hk hr W V).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  refine (sum_le_sum (g := fun _ => C^2) fun y _ => ?_).trans ?_
  · rw [sq]
    exact mul_le_mul (hw _) (hv _) (abs_nonneg _) ((abs_nonneg _).trans (hw y))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)

theorem cross_self (S T : Finset Poly) (B M : Poly) (k : ℕ) (f : Frequency) (W : Poly → ℝ) :
    ‖cross S T B M k f f W W‖ = ∑ x ∈ S, ∑ y ∈ T, ‖part B M k f W x y‖^2 := by
  have he : cross S T B M k f f W W =
      ((∑ x ∈ S, ∑ y ∈ T, ‖part B M k f W x y‖^2 : ℝ):ℂ) := by
    rw [cross]
    simp only [Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)]

theorem cross_two (S T : Finset Poly) (B M : Poly) (k : ℕ) (f g : Frequency) (W V : Poly → ℝ) :
    ‖cross S T B M k f g W V‖ ≤
      ‖cross S T B M k f f W W‖ + ‖cross S T B M k g g V V‖ := by
  rw [cross_self,cross_self,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul,Complex.norm_conj]
  exact (show ∀ a b : ℝ, a*b ≤ a^2 + b^2 from
    fun a b => by nlinarith only [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]) _ _

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

variable {B M D u v x y z : Poly} {m k a w h r e l : ℕ} {f g : Frequency}
    {S T R : Finset Poly} {W V : Poly → ℝ} {C L : ℝ}

theorem shifted_product (hk : B.natDegree+𝓹*M.natDegree+k ≤ h)
    (hz : z ∈ vectors k) (v : Poly) (W : Poly → ℝ) :
    ∑ y ∈ monicJet B v h, |W y| * |W (y+jump B M z)| ≤
      ∑ y ∈ monicJet B v h, W y ^ 2 := by
  have ht := translate_jet (u := v) (jump_closed B M hz hk) (fun y => W y ^ 2)
  have hh : 2 * (∑ y ∈ monicJet B v h, |W y| * |W (y+jump B M z)|) ≤
      (∑ y ∈ monicJet B v h, W y ^ 2) + (∑ y ∈ monicJet B v h, W (y+jump B M z) ^ 2) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    exact (show ∀ a b : ℝ, 2*(|a| * |b|) ≤ a^2+b^2 by
      intro a b
      nlinarith only [sq_nonneg (|a| - |b|),sq_abs a,sq_abs b]) _ _
  linarith only [ht,hh]

theorem cross_diag (hb : B.Monic) (hm : M.Monic)
    (hk : B.natDegree+𝓹*M.natDegree+k ≤ h) (u v : Poly) (w : ℕ)
    (f : Frequency) (W : Poly → ℝ) :
    ‖cross (monicJet B u w) (monicJet B v h) B M k f f W W‖ ≤
      (𝓺:ℝ)^k * (monicJet B u w).card *
        ((familyRad B u (B.natDegree+w) k (pullForm f) : ℝ) *
          ∑ y ∈ monicJet B v h, W y ^ 2) := by
  let R := radicalSet (vectors k) (jetBox B u (B.natDegree+w)) (pullForm f)
  have hr (z) (hz : z ∈ vectors k) (hy : (liveYs B M u v w h f f z).Nonempty) : z ∈ R := by
    obtain ⟨y,hy⟩ := hy
    exact live_diagonal hb hm hy hz
  refine (cross_le hk hr W W).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [familyRad,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => le_trans ?_ (shifted_product hk (mem_filter.mp hz).1 v W)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem cross_small (hb : B.Monic) (hm : M.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hv : Balanced B v e) (hk : B.natDegree+𝓹*M.natDegree+k ≤ h)
    (hD : Relation (pullForm f) (B.natDegree+w+k) r (D^𝓹))
    (hr : r ≤ width (pullForm f) (B.natDegree+w+k))
    (hz : r ≤ k) (hw : r+e ≤ w) (W : Poly → ℝ) :
    ‖cross (monicJet B u w) (monicJet B v h) B M k f f W W‖ ≤
      (𝓺:ℝ)^(k+(w+1-r)+k) * loss B (D^𝓹) *
        ∑ y ∈ monicJet B v h, W y ^ 2 := by
  have h₁ := restricted_kernel hb hs ha hv hD hr hz hw
  have h₂ := rad_swap (vectors_closed k) (jet_closed B u (B.natDegree+w)) (pullForm f)
  have h₃ : (monicJet B u w).card * familyRad B u (B.natDegree+w) k (pullForm f) ≤
      loss B (D^𝓹) * 𝓺^(w+1-r) * 𝓺^k := by
    rw [monic_jet_size hb hs ha hv (by omega),familyRad,mul_comm,← jet_size hb hs ha.symm hv
      (show e ≤ w by omega),h₂,card_vectors]
    exact Nat.mul_le_mul_right _ h₁
  have hh : ((monicJet B u w).card:ℝ) * familyRad B u (B.natDegree+w) k (pullForm f) ≤
      loss B (D^𝓹) * (𝓺:ℝ)^(w+1-r) * (𝓺:ℝ)^k := by exact_mod_cast h₃
  refine (cross_diag hb hm hk u v w f W).trans ?_
  rw [← mul_assoc,mul_assoc ((𝓺:ℝ)^k),pow_add,pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^k)).trans_eq (by ring)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-- A collection of moduli and compatible parameter classes. -/
structure Family (b e : ℕ) where
  mods : Finset Poly
  sets : Poly → Finset Poly
  center : Poly → Poly
  standard : mods ⊆ monics b
  free : ∀ B ∈ mods, Squarefree B
  matchAt : ∀ B ∈ mods, dual B 0 (center B)
  params : ∀ B ∈ mods, sets B ⊆ vectors b
  balanced : ∀ B ∈ mods, ∀ u ∈ sets B, Both B (center B) u e

variable {b e h w k l : ℕ} (A : Family b e) {B u M y : Poly}
    {W : Poly → Poly → ℝ} {f g : Frequency}

def Family.other (B u : Poly) := A.center B-u

theorem Family.monic (hb : B ∈ A.mods) : monicAt b B := mem_monics.mp (A.standard hb)

theorem Family.pairedAt (hb : B ∈ A.mods) (u : Poly) : dual B u (A.other B u) :=
  (A.matchAt B hb).partner u

theorem Family.bal (hb : B ∈ A.mods) (hu : u ∈ A.sets B) : Balanced B (A.other B u) e :=
  (A.balanced B hb u hu).2

theorem Family.card (b e : ℕ) (A : Family b e) :
    (∑ B ∈ A.mods, (A.sets B).card) ≤ 𝓺^(2*b) := by
  refine (sum_le_sum (g := fun _ => 𝓺^b) fun B hb =>
    (card_le_card (A.params B hb)).trans_eq (card_vectors b)).trans ?_
  rw [sum_const,smul_eq_mul,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ ((card_le_card A.standard).trans_eq (card_monics b))

theorem Family.unique (hb : B ∈ A.mods) (hc : IsCoprime B y)
    (h : ℕ) : ((A.sets B).filter (fun u => y ∈ monicJet B (A.other B u) h)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx x' hx'
  obtain ⟨hu,hj⟩ := mem_filter.mp hx
  obtain ⟨hu',hj'⟩ := mem_filter.mp hx'
  have h₁ := (mem_monicJet.mp hj).2
  have h₂ := (mem_monicJet.mp hj').2
  have hv : B ∣ x-x' := by
    have he : B ∣ (x-x')*y := by
      rw [show (x-x')*y =
        (derivative y-A.other B x*y)-(derivative y-A.other B x'*y) by unfold Family.other;ring]
      exact dvd_sub h₁ h₂
    exact hc.dvd_of_dvd_mul_right he
  have hx₀ := vector_sub (A.params B hb hu) (A.params B hb hu')
  by_contra hne
  have ht := short_degree hx₀ (sub_ne_zero.mpr hne)
  exact ht.not_ge ((A.monic hb).2 ▸ natDegree_le_of_dvd hv (sub_ne_zero.mpr hne))

theorem Family.energy (hb : B ∈ A.mods) (h : ℕ) (W : Poly → ℝ)
    (hw : ∀ y, W y ≠ 0 → IsCoprime B y) :
    ∑ u ∈ A.sets B, ∑ y ∈ monicJet B (A.other B u) h, W y ^ 2 ≤
      ∑ y ∈ monics (b+h), W y ^ 2 := by
  simp only [monicJet,sum_filter,(A.monic hb).2]
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  by_cases he : W y = 0
  · simp [he]
  have hu := A.unique hb (hw y he) h
  have hf (u) : y ∈ monicJet B (A.other B u) h ↔ jet B (A.other B u) y := by
    rw [monicJet,mem_filter,(A.monic hb).2,and_iff_right hy]
  simp only [hf] at hu
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hu)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-- Counting either recurrence or both, with the cheaper count retained. -/
def ticket (l r s : ℕ) := min (2*l) (min (l+2*r+1) (3*r+2*s+2))

variable {b w h k a l m t e U G τ r s : ℕ} {M : Poly} {f : Frequency}

theorem ticket_bound (hm : M.Monic) (hl : M.natDegree+l ≤ a) :
    (slice M a l r s).card ≤ 𝓺^(ticket l r s) := by
  have h₁ := ((card_le_card (show slice M a l r s ⊆ firstSet M a l r from filter_subset _ _))).trans
    (first_bound hm hl)
  have h₂ := slice_bound (r := r) (s := s) hm hl
  have h₃ := (card_le_card (show slice M a l r s ⊆ pairSet l from
    (filter_subset _ _).trans (filter_subset _ _))).trans_eq (pair_card l)
  unfold ticket
  rcases min_choice (2*l) (min (l+2*r+1) (3*r+2*s+2)) with hn|hn
  · rw [hn];exact h₃
  rw [hn]
  rcases min_choice (l+2*r+1) (3*r+2*s+2) with hn|hn
  · rw [hn];exact h₁
  · rw [hn];exact h₂

/-- Dimensions before taking moments. The second factor has degree b+h.
The shift variable has length k after prescribing both sets of digits. -/
structure Budget (M : Poly) (b w h k a l m t e U G τ : ℕ) : Prop where
  prime : 5 ≤ 𝓹
  allowance : 𝓹 ≤ U
  balance : e ≤ U
  head : w+h=𝓹*a
  obs : (b+w+k)/𝓹=l
  lift : M.natDegree+l ≤ a
  step : b+𝓹*M.natDegree+k ≤ h
  split : m+t=a+1
  short : 𝓹*m+e ≤ w
  long : h+e < 𝓹*t
  fit : 𝓹*t ≤ h+3*U
  full : 2*l+τ+20*U ≤ 𝓹*min m t
  enough : max l (3*G)+τ+20*U ≤ k
  large : 3*G+τ+20*U ≤ 𝓹*G
  little : 𝓹*G ≤ k
  room : 𝓹*G+e ≤ w
  scale : (a+1)*(l+1) ≤ 𝓺^U

theorem next_width (f : Frequency) {n n' : ℕ} (hn : n ≤ n'+1) :
    width f n ≤ width f n' + 1 := by
  obtain ⟨D,hD⟩ := rel_width f n'
  exact Relation.min (D := D) ⟨hD.ne,hD.deg.trans (by omega),
    fun _ ht => hD.vanishes _ (vectors_le ht (by omega))⟩

theorem rank_offset {m n : ℕ} (f : Frequency) (hm : 0 < m) (hl : (m+k)/𝓹=n) :
    min (min m k) (𝓹*width f n-2*𝓹) ≤ hRank (pullForm f) m k := by
  let j := (m+k-1)/𝓹
  have hn : n ≤ j+1 := by
    have h₀ : 𝓹*n ≤ m+k := hl ▸ Nat.mul_div_le _ _
    have h₁ : m+k-1 < 𝓹*(j+1) := Nat.lt_mul_div_succ _ char_pos
    exact (Nat.mul_le_mul_left_iff char_pos).mp (by omega)
  have hv := Nat.mul_le_mul_left 𝓹 (next_width f hn)
  rw [mul_add,mul_one] at hv
  exact le_trans (by omega) (pull_rank f (show m+k=m+k-1+1 by omega) (show (m+k-1)/𝓹=j from rfl))

variable (p : Budget M b w h k a l m t e U G τ)
include p

theorem Budget.basic : 2 ≤ U ∧ 0 < k := by
  have := p.prime
  have := p.allowance
  have := p.enough
  exact ⟨by omega,by omega⟩

theorem Budget.exp_two (hr : r < min m t) (hg : G ≤ r+s) :
    ticket l r s + τ + 12*U ≤ 𝓹*r + min (min (w-𝓹*r) k) (𝓹*s-2*𝓹) := by
  have h₁ := p.short
  have h₂ := p.enough
  have h₃ := p.full
  have h₄ := p.large
  have h₅ := Nat.mul_le_mul_left 𝓹 (show r ≤ m by omega)
  have h₆ := Nat.mul_le_mul_left 𝓹 (show min m t ≤ m by omega)
  have h₇ := Nat.mul_le_mul_right r (show 2 ≤ 𝓹 by have := p.prime;omega)
  have h₈ := Nat.mul_le_mul_right (r+s-G) (show 3 ≤ 𝓹 by have := p.prime;omega)
  rw [Nat.mul_sub 𝓹,mul_add 𝓹] at h₈
  have h₉ := Nat.mul_le_mul_left 𝓹 hg
  rw [mul_add] at h₉
  have := p.allowance
  have := p.prime
  unfold ticket
  omega

theorem Budget.rank_cost (hr : r < min m t) (hg : G ≤ r+s)
    (hf : width f (l-r) = s) :
    ticket l r s + τ + 12*U ≤
      𝓹*r + min (w-𝓹*r) (hRank (pullForm f) (b+(w-𝓹*r)) k) := by
  have h₁ := p.short
  have h₃ := Nat.mul_le_mul_left 𝓹 (min_le_left m t)
  have ht := Nat.mul_lt_mul_of_pos_left hr char_pos
  have hq : (b+(w-𝓹*r)+k)/𝓹=l-r := by
    rw [show b+(w-𝓹*r)+k=b+w+k-𝓹*r by omega,
      Nat.sub_mul_div,p.obs]
  have h₀ := rank_offset f (show 0 < b+(w-𝓹*r) by omega) hq
  rw [hf] at h₀
  exact (p.exp_two hr hg).trans (Nat.add_le_add_left (by omega) _)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Summation over all first-order parameters and moduli. Keep the size
of the exponential saving on the left of each inequality.
-/

variable {b w h k a l m t e U G τ r s d L : ℕ} {M B u : Poly}
    {f g : Frequency} {A : Family b e}

abbrev Table := Poly → Frequency → Poly → ℝ

def massExp (b w h k : ℕ) := 2*b+w+h+2*k

def charge (A : Family b e) (M : Poly) (w h k : ℕ) (W : Table)
    (f g : Frequency) (B u : Poly) :=
  ‖cross (monicJet B u w) (monicJet B (A.other B u) h) B M k f g (W B f) (W B g)‖

def bill (A : Family b e) (M : Poly) (w h k : ℕ) (W : Table) (f g : Frequency) :=
  ∑ B ∈ A.mods, ∑ u ∈ A.sets B, charge A M w h k W f g B u

theorem bill_nonneg (A : Family b e) (M : Poly) (w h k : ℕ) (W : Table) (f g : Frequency) :
    0 ≤ bill A M w h k W f g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

def weightBound (A : Family b e) (l U : ℕ) (W : Table) : Prop :=
  ∀ B ∈ A.mods, ∀ f ∈ modes l, ∀ y, |W B f y| ≤ (𝓺:ℝ)^U

def divisorBound (n U : ℕ) : Prop :=
  ∀ x : Poly, x ≠ 0 → x.natDegree ≤ n → (monicDivs x).card ≤ 𝓺^U

def projected (A : Family b e) (M : Poly) (w h k l U G : ℕ) (W : Table) : Prop :=
  ∀ f ∈ modes l, width f l ≤ G → ∀ B ∈ A.mods,
  ∃ V : Poly → ℝ, (∀ y, V y ≠ 0 → IsCoprime B y) ∧
    (∑ y ∈ monics (b+h), V y ^ 2) ≤
      (𝓺:ℝ)^(b+h+width (pullForm f) (b+w+k)+U-k) ∧
    ∀ x y, monicAt (b+w) x → monicAt (b+h) y →
      part B M k f (W B f) x y = part B M k f V x y

theorem qpow_le {i j : ℕ} (h : i ≤ j) : (𝓺:ℝ)^i ≤ (𝓺:ℝ)^j :=
  pow_le_pow_right₀ order_gt_one_real.le h

theorem plus_qpow {i j n : ℕ} (h : i < n) (h' : j < n) : 𝓺^i + 𝓺^j ≤ 𝓺^n := by
  have he := order_ge
  have hv : 𝓺^i ≤ 𝓺^(n-1) := Nat.pow_le_pow_right order_pos (by omega)
  have hu : 𝓺^j ≤ 𝓺^(n-1) := Nat.pow_le_pow_right order_pos (by omega)
  have hs := Nat.mul_le_mul_right (𝓺^(n-1)) he
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
  omega

theorem plus_qpow_real {i j n : ℕ} (h : i < n) (h' : j < n) :
    (𝓺:ℝ)^i + (𝓺:ℝ)^j ≤ (𝓺:ℝ)^n := by exact_mod_cast plus_qpow h h'

theorem Family.uniform (A : Family b e) {F : Poly → Poly → ℝ}
    (hf : ∀ B ∈ A.mods, ∀ u ∈ A.sets B, F B u ≤ (𝓺:ℝ)^L) :
    (∑ B ∈ A.mods, ∑ u ∈ A.sets B, F B u) ≤ (𝓺:ℝ)^(2*b+L) := by
  refine (sum_le_sum fun B hB => sum_le_sum fun u hu => hf B hB u hu).trans ?_
  simp only [sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Family.card b e A) (by positivity)

theorem Family.radical (A : Family b e) (hw : e ≤ w) (hd : divisorBound (b+w) U)
    (hU : 0 < U) (f : Frequency) (k : ℕ) :
    (∑ B ∈ A.mods, ∑ u ∈ A.sets B, familyRad B u (b+w) k f) *
        𝓺^min w (hRank f (b+w) k) ≤ 𝓺^(2*b+k+2*U) := by
  have hj (B) (hb : B ∈ A.mods) (u) (hu : u ∈ A.sets B) :
      (jetBox B u (b+w)).card = 𝓺^w := by
    have hv := jet_size (A.monic hb).1 (A.free B hb) (A.pairedAt hb u).symm (A.bal hb hu) hw
    rwa [(A.monic hb).2] at hv
  have h₀ := average_rad A.standard A.params
    (fun x hx hn => hd x hn (short_degree hx hn).le) hj f k
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^w)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ h₀).trans ?_
  rw [add_mul,add_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
  have h₁ := hRank_le f (b+w) k
  exact plus_qpow (by omega) (by omega)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Summing the high frequencies, first over the residue variable
and then over the shorter multiplication kernel.
-/
variable {b w h k a l m t e U G τ r s d L : ℕ} {M B u : Poly}
    {f g : Frequency} {A : Family b e} {W : Table}
    (p : Budget M b w h k a l m t e U G τ)
    (hm : M.Monic) (hw : weightBound A l U W)
    (ht : (f,g) ∈ slice M a l r s)

theorem pair_modes (ht : (f,g) ∈ slice M a l r s) : f ∈ modes l ∧ g ∈ modes l :=
  mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1

include p hm hw ht

theorem Budget.individual {R : Finset Poly} (hb : B ∈ A.mods) (hu : u ∈ A.sets B)
    (hr : ∀ z ∈ vectors k, (liveYs B M u (A.other B u) w h f g z).Nonempty → z ∈ R)
    (hd : d ≤ min m t) (hd' : d ≤ r) :
    charge A M w h k W f g B u ≤
      (𝓺:ℝ)^(k+w+𝓹*(t-d)+2*U) * R.card := by
  have hB := A.monic hb
  have h₀ := A.free B hb
  have ha := A.pairedAt hb u
  have hv := A.bal hb hu
  have hk : B.natDegree+𝓹*M.natDegree+k ≤ h := by rw [hB.2]; exact p.step
  have hi : r = width (diffForm M (f,g)) a := (mem_filter.mp (mem_filter.mp ht).1).2.symm
  have he := p.split
  have hc (z) : ((liveYs B M u (A.other B u) w h f g z).card:ℝ) ≤ (𝓺:ℝ)^(𝓹*(t-d)) := by
    have h₁ := live_cost hB.1 hm h₀ ha hv p.short p.long f g z
    have h₂ := width_le_rank (diffForm M (f,g)) (show t+m=a+1 by omega)
      (show d ≤ t by omega) (show d ≤ m by omega) (hd'.trans_eq hi)
    exact_mod_cast h₁.trans (Nat.pow_le_pow_right order_pos
      (Nat.mul_le_mul_left 𝓹 (Nat.sub_le_sub_left h₂ t)))
  obtain ⟨hf,hg⟩ := pair_modes ht
  refine (cross_high hk hr hc (hw B hb f hf) (hw B hb g hg)).trans_eq ?_
  have hes : e ≤ w := by have := p.short;omega
  rw [monic_jet_size hB.1 h₀ ha hv hes,Nat.cast_pow,pow_add,pow_add,pow_add,pow_mul]
  ring

theorem Budget.full_bound (hr : min m t ≤ r) :
    bill A M w h k W f g * (𝓺:ℝ)^(ticket l r s + τ + U) ≤ (𝓺:ℝ)^massExp b w h k := by
  let d := min m t
  have hh (B) (hb : B ∈ A.mods) (u) (hu : u ∈ A.sets B) :
      charge A M w h k W f g B u ≤ (𝓺:ℝ)^(k+w+𝓹*(t-d)+2*U+k) := by
    have hx := p.individual hm hw ht hb hu (R := vectors k) (fun _ h _ => h) le_rfl hr
    rwa [card_vectors,Nat.cast_pow,← pow_add] at hx
  refine (mul_le_mul_of_nonneg_right (A.uniform hh) (by positivity)).trans ?_
  rw [← pow_add,Nat.mul_sub]
  apply qpow_le
  have hd := Nat.mul_le_mul_left 𝓹 (show d ≤ t from min_le_right _ _)
  have ha : 2*l+τ+20*U ≤ 𝓹*d := p.full
  have hf := p.fit
  unfold massExp ticket
  omega

theorem Budget.middle_bound (hr : r < min m t) (hg : G ≤ r+s)
    (hd : divisorBound (b+w) U) :
    bill A M w h k W f g * (𝓺:ℝ)^(ticket l r s + τ + U) ≤ (𝓺:ℝ)^massExp b w h k := by
  let D := recur (diffForm M (f,g)) a
  let j := w-𝓹*r
  let F := shiftForm g D
  let R := pullForm F
  let C := k+w+𝓹*(t-r)+2*U
  let N := min j (hRank R (b+j) k)
  have h₀ := p.short
  have hh := Nat.mul_lt_mul_of_pos_left hr char_pos
  have h₁ := Nat.mul_le_mul_left 𝓹 (min_le_left m t)
  have h₂ := Nat.mul_le_mul_left 𝓹 (min_le_right m t)
  have hD : Relation (diffForm M (f,g)) a r D := by
    have he : r = width (diffForm M (f,g)) a := (mem_filter.mp (mem_filter.mp ht).1).2.symm
    rw [he]
    exact recur_rel _ _
  have hF : width F (l-r) = s := by
    have he := (mem_filter.mp ht).2
    unfold levelTwo at he
    rwa [(mem_filter.mp (mem_filter.mp ht).1).2] at he
  have hd' : divisorBound (b+j) U := fun x hx hl => hd x hx
    (hl.trans (by unfold j;omega))
  have hb (B) (hB : B ∈ A.mods) (u) (hu : u ∈ A.sets B) :
      charge A M w h k W f g B u ≤ (𝓺:ℝ)^C * familyRad B u (b+j) k R := by
    have hx := fun z => live_short (z := z) (A.monic hB).1 hm (A.free B hB) (A.pairedAt hB u)
      p.head (by omega) hD k
    have hi := p.individual hm hw ht hB hu hx hr.le le_rfl
    rwa [(A.monic hB).2] at hi
  have hj : e ≤ j := by unfold j;omega
  have ht₀ := A.radical hj hd' (by have := p.basic;omega) R k
  let T := ∑ B ∈ A.mods, ∑ u ∈ A.sets B, familyRad B u (b+j) k R
  have hT : (T:ℝ) * (𝓺:ℝ)^N ≤ (𝓺:ℝ)^(2*b+k+2*U) := by exact_mod_cast ht₀
  have hb' : bill A M w h k W f g ≤ (𝓺:ℝ)^C * T := by
    unfold T
    simp only [Nat.cast_sum,mul_sum]
    exact sum_le_sum fun B hB => sum_le_sum fun u hu => hb B hB u hu
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (𝓺:ℝ)^N)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (by positivity))
    (by positivity)).trans ?_
  rw [mul_right_comm _ ((𝓺:ℝ)^(ticket l r s+τ+U)),mul_assoc ((𝓺:ℝ)^C) (T:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity))
    (by positivity)).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  apply qpow_le
  have hx : ticket l r s+τ+12*U ≤ 𝓹*r+N := p.rank_cost hr hg hF
  have hy := p.fit
  unfold C massExp
  rw [Nat.mul_sub]
  omega

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Bounding individual terms with a short recurrence. The average over
moduli compensates for their common factors with that recurrence.
-/
variable {b w h k a l m t e U G τ r s : ℕ} {M B D u : Poly}
    {f g : Frequency} {A : Family b e} {W : Table}
    (p : Budget M b w h k a l m t e U G τ)
    (hm : M.Monic) (hp : projected A M w h k l U G W)
    (hd : divisorBound (b+w) U)

theorem change_part {V W : Poly → ℝ} (hb : B ∈ A.mods)
    (hv : ∀ x y, monicAt (b+w) x → monicAt (b+h) y →
      part B M k f W x y = part B M k f V x y) (u v : Poly) :
    cross (monicJet B u w) (monicJet B v h) B M k f f W W =
      cross (monicJet B u w) (monicJet B v h) B M k f f V V := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hx' := (mem_monicJet.mp hx).1
  have hy' := (mem_monicJet.mp hy).1
  rw [(A.monic hb).2] at hx' hy'
  rw [hv x y hx' hy']

include p hm hp

theorem Budget.one_modulus (hb : B ∈ A.mods) (hf : f ∈ modes l) (hg : width f l ≤ G)
    (he : width (pullForm f) (b+w+k) = r)
    (hD : Relation (pullForm f) (b+w+k) r (D^𝓹))
    (hr : r ≤ k) (hw : r+e ≤ w) :
    ∑ u ∈ A.sets B, charge A M w h k W f f B u ≤
      loss B (D^𝓹) * (𝓺:ℝ)^(b+h+k+w+1+U) := by
  obtain ⟨V,hv,hV,hi⟩ := hp f hf hg B hb
  rw [he] at hV
  have hB := A.monic hb
  have hx : B.natDegree+𝓹*M.natDegree+k ≤ h := hB.2.symm ▸ p.step
  have hD' : Relation (pullForm f) (B.natDegree+w+k) r (D^𝓹) := by rwa [hB.2]
  have he' : r ≤ width (pullForm f) (B.natDegree+w+k) := by rw [hB.2,he]
  have h₁ (u) (hu : u ∈ A.sets B) : charge A M w h k W f f B u ≤
      (𝓺:ℝ)^(k+(w+1-r)+k) * loss B (D^𝓹) *
        ∑ y ∈ monicJet B (A.other B u) h, V y ^ 2 := by
    rw [charge,change_part hb hi]
    exact cross_small hB.1 hm (A.free B hb) (A.pairedAt hb u)
      (A.bal hb hu) hx hD' he' hr hw V
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((A.energy hb h V hv).trans hV) (by positivity)).trans ?_
  rw [mul_comm _ ((loss B (D^𝓹)):ℝ),mul_assoc,← pow_add]
  have := p.step
  exact mul_le_mul_of_nonneg_left (qpow_le (by omega)) (by positivity)

include hd

theorem Budget.one_frequency (hf : f ∈ modes l) (hg : width f l ≤ G) :
    bill A M w h k W f f ≤ (𝓺:ℝ)^(2*b+w+h+k+1+2*U) := by
  let r := width (pullForm f) (b+w+k)
  have hh : r ≤ 𝓹*G := (pull_width_le f p.obs).trans (Nat.mul_le_mul_left _ hg)
  have hr := hh.trans p.little
  have hw : r+e ≤ w := (Nat.add_le_add_right hh e).trans p.room
  obtain ⟨D,hD⟩ := pull_minimal f (show 2*r ≤ b+w+k by omega)
  have h₀ := hd _ hD.ne (show (D^𝓹).natDegree ≤ b+w from
    hD.deg.trans (by change r ≤ b+w; omega))
  have hl : (∑ B ∈ A.mods, (loss B (D^𝓹):ℝ)) ≤ (𝓺:ℝ)^b*(𝓺:ℝ)^U := by
    exact_mod_cast loss_sum hD.ne A.standard h₀
  refine (sum_le_sum fun B hb => p.one_modulus hm hp hb hf hg (r := r) rfl hD hr hw).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact qpow_le (by omega)

theorem Budget.short_bound (ht : (f,g) ∈ slice M a l r s) (hg : r+s < G) :
    bill A M w h k W f g * (𝓺:ℝ)^(ticket l r s + τ + U) ≤ (𝓺:ℝ)^massExp b w h k := by
  obtain ⟨h₁,h₂⟩ := slice_small hm p.lift ht
  obtain ⟨hf,hg'⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1
  have hc : bill A M w h k W f g ≤ bill A M w h k W f f + bill A M w h k W g g := by
    unfold bill
    rw [← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun u _ => cross_two _ _ _ _ _ _ _ _ _
  have hh := hc.trans (add_le_add (p.one_frequency hm hp hd hf (h₁.trans hg.le))
    (p.one_frequency hm hp hd hg' (h₂.trans hg.le)))
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [add_mul,← pow_add]
  apply plus_qpow_real
  all_goals
    have := p.enough
    have := p.basic
    unfold massExp ticket
    omega

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The full square and the two successive partitions of its frequency pairs.
-/
open scoped ComplexConjugate

variable {b w h k a l m t e U G τ r s : ℕ} {M B u : Poly}
    {f g : Frequency} {A : Family b e} {W : Table}

def discrepancySum (B M : Poly) (k l : ℕ) (W : Table) (x y : Poly) :=
  ∑ f ∈ modes l, part B M k f (W B f) x y

def localEnergy (A : Family b e) (M : Poly) (w h k l : ℕ) (W : Table) (B u : Poly) :=
  ∑ x ∈ monicJet B u w, ∑ y ∈ monicJet B (A.other B u) h,
    ‖discrepancySum B M k l W x y‖^2

def totalEnergy (A : Family b e) (M : Poly) (w h k l : ℕ) (W : Table) :=
  ∑ B ∈ A.mods, ∑ u ∈ A.sets B, localEnergy A M w h k l W B u

theorem square_pair (l : ℕ) (F : Frequency → ℂ) :
    ((‖∑ f ∈ modes l, F f‖^2:ℝ):ℂ) = ∑ t ∈ pairSet l, F t.1 * conj (F t.2) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,pairSet,sum_product]
  simp only [sum_mul,mul_sum]
  exact sum_comm

theorem local_expand (A : Family b e) (M : Poly) (w h k l : ℕ) (W : Table) (B u : Poly) :
    localEnergy A M w h k l W B u ≤ ∑ z ∈ pairSet l, charge A M w h k W z.1 z.2 B u := by
  let S := monicJet B u w
  let T := monicJet B (A.other B u) h
  have he : (localEnergy A M w h k l W B u:ℂ) =
      ∑ z ∈ pairSet l, cross S T B M k z.1 z.2 (W B z.1) (W B z.2) := by
    unfold cross
    rw [sum_comm]
    simp only [localEnergy,Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun y _ => square_pair l (fun f => part B M k f (W B f) x y)
  have hh := norm_sum_le (pairSet l) (fun z => cross S T B M k z.1 z.2 (W B z.1) (W B z.2))
  rw [← he,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

theorem energy_expand (A : Family b e) (M : Poly) (w h k l : ℕ) (W : Table) :
    totalEnergy A M w h k l W ≤ ∑ z ∈ pairSet l, bill A M w h k W z.1 z.2 := by
  refine (sum_le_sum fun B _ => sum_le_sum fun u _ => local_expand A M w h k l W B u).trans_eq ?_
  unfold bill
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem levels_sum (M : Poly) (a l : ℕ) (F : Double → ℝ) :
    ∑ z ∈ pairSet l, F z =
      ∑ r ∈ range (a+1), ∑ s ∈ range (l+1), ∑ z ∈ slice M a l r s, F z := by
  have h₀ (z) (_ : z ∈ pairSet l) : levelOne M a z ∈ range (a+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (width_le _ _))
  rw [← sum_fiberwise_of_maps_to (g := levelOne M a) h₀]
  refine sum_congr rfl fun r _ => ?_
  have h₁ (z) (_ : z ∈ firstSet M a l r) : levelTwo M a l z ∈ range (l+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((width_le _ _).trans (Nat.sub_le _ _)))
  exact (sum_fiberwise_of_maps_to (g := levelTwo M a l) h₁ F).symm

theorem variance_bound (p : Budget M b w h k a l m t e U G τ) (hm : M.Monic)
    (hh : ∀ r s, ∀ z ∈ slice M a l r s,
      bill A M w h k W z.1 z.2 * (𝓺:ℝ)^(ticket l r s + τ + U) ≤ (𝓺:ℝ)^massExp b w h k) :
    totalEnergy A M w h k l W * (𝓺:ℝ)^τ ≤ (𝓺:ℝ)^massExp b w h k := by
  have h₁ (r s) :
      (∑ z ∈ slice M a l r s, bill A M w h k W z.1 z.2) * (𝓺:ℝ)^τ * (𝓺:ℝ)^U ≤
        (𝓺:ℝ)^massExp b w h k := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (𝓺:ℝ)^ticket l r s)
    rw [← mul_assoc,← mul_assoc,mul_comm ((𝓺:ℝ)^ticket l r s),mul_assoc,← pow_add,
      mul_assoc,← pow_add,← Nat.add_assoc]
    simp only [sum_mul]
    refine (sum_le_sum (hh r s)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ticket_bound hm p.lift) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (𝓺:ℝ)^U)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (energy_expand ..)
    (by positivity)) (by positivity)).trans ?_
  rw [levels_sum M a]
  simp only [sum_mul] at h₁ ⊢
  refine (sum_le_sum fun r _ => sum_le_sum fun s _ => h₁ r s).trans ?_
  rw [sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast p.scale) (by positivity)


theorem moment_bound (p : Budget M b w h k a l m t e U G τ) (hm : M.Monic)
    (hd : divisorBound (b+w) U) (hw : weightBound A l U W) (hp : projected A M w h k l U G W) :
    totalEnergy A M w h k l W * (𝓺:ℝ)^τ ≤ (𝓺:ℝ)^massExp b w h k := by
  apply variance_bound p hm
  rintro r s ⟨f,g⟩ ht
  rcases lt_or_ge r (min m t) with hr|hr
  · rcases lt_or_ge (r+s) G with hg|hg
    · exact p.short_bound hm hp hd ht hg
    · exact p.middle_bound hm hw ht hr hg hd
  · exact p.full_bound hm hw ht hr

end
end OddGoldbach.Critical.Wide

end
