import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportReduction

/- Chowla02 / Task02Pool.lean -/
/- PoolWeight -/
namespace Chowla02
open Finset
open scoped Classical

/-- Count pairs separately on each axis, even when the same pair is used
on several axes. -/
def poolTotal (I : Finset R3) (R : R3 → Finset MonicPair3) : ℕ :=
  ∑ p ∈ I, (R p).card

noncomputable def poolCoef (I : Finset R3) (R : R3 → Finset MonicPair3)
    (p : R3) (z : MonicPair3) : ℂ :=
  if z ∈ R p then (poolTotal I R : ℂ)⁻¹ else 0

theorem poolCoef_expand (I : Finset R3) (R : R3 → Finset MonicPair3)
    (F : R3 → MonicPair3 → ℂ) :
    (∑ p ∈ I, ∑ z ∈ I.biUnion R, poolCoef I R p z * F p z) =
      (poolTotal I R : ℂ)⁻¹ * ∑ p ∈ I, ∑ z ∈ R p, F p z := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hsub : R p ⊆ I.biUnion R := fun _ hz => mem_biUnion.mpr ⟨p,hp,hz⟩
  calc
    _ = ∑ z ∈ R p, poolCoef I R p z * F p z := by
      symm
      refine sum_subset hsub fun z _ hz => ?_
      rw [poolCoef, ite_eq_right hz, zero_mul]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun z hz => by rw [poolCoef, ite_eq_left hz]

theorem poolCoef_sum (I : Finset R3) (R : R3 → Finset MonicPair3)
    (h : poolTotal I R ≠ 0) :
    ∑ p ∈ I, ∑ z ∈ I.biUnion R, poolCoef I R p z = 1 := by
  have he := poolCoef_expand I R (fun _ _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  rw [he, ← Nat.cast_sum]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h)

theorem poolCoef_norm (I : Finset R3) (R : R3 → Finset MonicPair3)
    (p : R3) (z : MonicPair3) :
    ‖poolCoef I R p z‖ ≤ (poolTotal I R : ℝ)⁻¹ := by
  unfold poolCoef
  split
  · rw [norm_inv, Complex.norm_natCast]
  · rw [norm_zero]
    positivity

theorem poolCoef_mem {I : Finset R3} {R : R3 → Finset MonicPair3}
    {p : R3} {z : MonicPair3} (h : poolCoef I R p z ≠ 0) : z ∈ R p := by
  by_contra hz
  exact h (by rw [poolCoef, ite_eq_right hz])

end Chowla02

/- PoolCount -/
namespace Chowla02

/-- Under half occupancy every factor of the falling factorial is at
least half the pool size. The bound also holds for the empty choice. -/
theorem poolChoose {N t : ℕ} (h : 2*t ≤ N) :
    N^t ≤ (2*(t+1))^t * Nat.choose N t := by
  have hf : t.factorial ≤ (t+1)^t :=
    (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left (Nat.le_succ t) t)
  calc
    _ ≤ (2*(N+1-t))^t := Nat.pow_le_pow_left (by omega) _
    _ = 2^t * (N+1-t)^t := mul_pow _ _ _
    _ ≤ 2^t * N.descFactorial t := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N t)
    _ = 2^t * (t.factorial * N.choose t) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^t * ((t+1)^t * N.choose t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf)
    _ = _ := by rw [← Nat.mul_assoc, ← mul_pow]

/-- A quantitative supply of products of distinct degree-j primes coprime
to H. The floor in the pool bound and the loss from H are both included. -/
theorem poolGood {j t n : ℕ} {H : R3} (hj : 0 < j) (hh : H ≠ 0)
    (hu : H.natDegree ≤ 10*n) (ht : t ≤ n) (hb : 100*(n+1)*j ≤ 3^j) :
    3^(t*j) ≤ (8*j*(t+1))^t * (goodProducts (primePool3 j) H t).card := by
  let Q := 3^j / (2*j)
  let N := Q - H.natDegree / j
  have hp : 0 < 2*j := by omega
  have hQ : 50*(n+1) ≤ Q := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (show 50*(n+1)*(2*j) = 100*(n+1)*j by ring).trans_le hb
  have hloss := (Nat.div_le_self H.natDegree j).trans hu
  have hN : 2*t ≤ N := by dsimp only [N]; omega
  have hscale : 3^j ≤ 4*j*N := by
    have hQN : Q+1 ≤ 2*N := by dsimp only [N]; omega
    calc
      _ ≤ (Q+1)*(2*j) := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self Q)).le
      _ ≤ (2*N)*(2*j) := Nat.mul_le_mul_right _ hQN
      _ = _ := by ring
  have hchoose : N.choose t ≤ (goodProducts (primePool3 j) H t).card :=
    goodProducts_primePool3_lower hj hh t
  calc
    _ = (3^j)^t := by rw [Nat.mul_comm t j, pow_mul]
    _ ≤ (4*j*N)^t := Nat.pow_le_pow_left hscale _
    _ = (4*j)^t * N^t := mul_pow _ _ _
    _ ≤ (4*j)^t * ((2*(t+1))^t * N.choose t) := Nat.mul_le_mul_left _ (poolChoose hN)
    _ = (8*j*(t+1))^t * N.choose t := by
      rw [← Nat.mul_assoc, ← mul_pow, show 4*j*(2*(t+1)) = 8*j*(t+1) by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ hchoose

end Chowla02

/- PoolBand -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Choose t distinct allowed degree-j primes and one allowed degree-q prime. -/
noncomputable def poolBand (j q t : ℕ) (H : R3) : Finset R3 :=
  (goodProducts (primePool3 j) H t ×ˢ goodProducts (primePool3 q) H 1).image
    (fun z => z.1*z.2)

theorem poolBand_spec {j q t : ℕ} {H Z : R3} (hj : j < q) (hz : Z ∈ poolBand j q t H) :
    Z.Monic ∧ Z.natDegree = t*j+q ∧ Squarefree Z ∧ IsCoprime Z H ∧ ¬Z ∣ H ∧
    ∃ S : Finset R3, Z = (∏ P ∈ S,P) ∧
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P.natDegree = j ∨ P.natDegree = q)) := by
  obtain ⟨⟨A,B⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ham,had,has,hac,_⟩ := goodProducts_spec (primePool3_spec j) ha
  obtain ⟨hbm,hbd,hbs,hbc,hbn⟩ := goodProducts_spec (primePool3_spec q) hb
  have hc : IsCoprime A B :=
    goodProducts_coprime_of_ne hj.ne (primePool3_spec j) (primePool3_spec q) ha hb
  refine ⟨ham.mul hbm, ?_, squarefree_mul_iff.mpr ⟨hc.isRelPrime,has,hbs⟩, hac.mul_left hbc,
    fun hd => hbn (by decide) ((dvd_mul_left B A).trans hd), ?_⟩
  · rw [natDegree_mul ham.ne_zero hbm.ne_zero, had, hbd, one_mul]
  obtain ⟨I,hi,hI⟩ := mem_image.mp (goodProducts_subset _ _ _ ha)
  obtain ⟨J,hj',hJ⟩ := mem_image.mp (goodProducts_subset _ _ _ hb)
  have h₁ (P : R3) (hp : P ∈ I) := primePool3_spec j P (mem_powerset.mp hi hp)
  have h₂ (P : R3) (hp : P ∈ J) := primePool3_spec q P (mem_powerset.mp hj' hp)
  have hd : Disjoint I J := disjoint_left.mpr fun P hpi hpj =>
    hj.ne ((h₁ P hpi).2.2.symm.trans (h₂ P hpj).2.2)
  refine ⟨I ∪ J, ?_, ?_⟩
  · rw [prod_union hd, hI, hJ]
  · intro P hp
    rcases mem_union.mp hp with hpi | hpj
    · obtain ⟨hm,hir,he⟩ := h₁ P hpi
      exact ⟨hm,hir,Or.inl he⟩
    · obtain ⟨hm,hir,he⟩ := h₂ P hpj
      exact ⟨hm,hir,Or.inr he⟩

theorem poolBand_card {j q : ℕ} (hj : j < q) (t : ℕ) (H : R3) :
    (poolBand j q t H).card =
      (goodProducts (primePool3 j) H t).card * (goodProducts (primePool3 q) H 1).card :=
  goodProducts_pair_card hj.ne (primePool3_spec j) (primePool3_spec q)

end Chowla02

/- PoolControl -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

def poolDegree (n d e r : ℕ) := Window.wideA n d e r + Window.wideV d e r

/-- Unnormalized form of the desired bound after choosing the axes and
the finite sets of witnesses. -/
def PoolCancellation (n d e r : ℕ) (M L a b : R3) (I : Finset R3)
    (R : R3 → Finset MonicPair3) : Prop :=
  ∀ χ : AddChar (V3 (n-d-e)) ℂ,
    (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*(r/1000) ∧ ∀ x : V3 (n-d-e),
      (∃ v : R3, v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
        x.val = q*v) → χ x = 1) →
    ‖∑ p ∈ I, ∑ z ∈ R p, dualRemainder p M L a b z χ‖ ≤ (3:ℝ)^poolDegree n d e r

variable {n d e r j u : ℕ} {I S P Q : Finset R3} {R : R3 → Finset MonicPair3}
  {M L a b h : R3}

theorem poolControl (H : Window n d e r)
    (he : M.natDegree = e) (hL : L.natDegree = d) (hm : M ≠ 0) (hl : L ≠ 0)
    (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hmon : ∀ p ∈ I, p.Monic) (hI : I.card ≤ 3^r)
    (hd : BandFamily (I.biUnion R) P Q j)
    (hs : ∀ p ∈ I, ∀ z ∈ R p, ShortBands n d e r M L p h z ∧
      ¬z.1.val ∣ W (p*(M*L)) h ∧ ¬z.2.val ∣ W (p*(M*L)) h)
    (hsize : 2^((2*n+2*r)/j)*3^(r+poolDegree n d e r) ≤ 3^u*poolTotal I R)
    (hu : PoolCancellation n d e r M L a b I R) :
    JointData n d e r u M L a b h S := by
  let T := poolTotal I R
  let D := poolDegree n d e r
  let B := (T:ℝ)⁻¹ * (3:ℝ)^D
  let A := (2:ℝ)^((2*n+2*r)/j)*B
  have ht : 0 < T := by
    by_contra! h
    have heq : poolTotal I R = 0 := Nat.eq_zero_of_le_zero h
    rw [heq,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (by positivity)
  have hs' (p : R3) (hp : p ∈ I) (z : MonicPair3) (hc : poolCoef I R p z ≠ 0) :=
    hs p hp z (poolCoef_mem hc)
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : BoxControl n r S I M L a b (pairMixture (I.biUnion R) (poolCoef I R)) A := by
    apply boxControl_of_bands H (fun p hp => ⟨hmon p hp,(hi p hp).1,(hi p hp).2.1⟩)
      hd (poolCoef I R) hm hl he hL (sub_eq_iff_eq_add'.mp hab) hf
      (fun p hp z _ hz => (hs' p hp z hz).2) hb
    intro p hp z _
    by_cases hz : poolCoef I R p z = 0
    · rw [hz,norm_zero,zero_mul]
      exact hb
    obtain ⟨_,_,_,_,_,_,hz₁,hz₂,_⟩ := (hs' p hp z hz).1
    rw [hz₁,hz₂]
    exact mul_le_mul_of_nonneg_right (poolCoef_norm I R p z) (by positivity)
  have hA : A*3^r ≤ 3^u := by
    have hx : (2:ℝ)^((2*n+2*r)/j)*3^(r+D) ≤ 3^u*T := by exact_mod_cast hsize
    have ht' : 0 < (T:ℝ) := by positivity
    unfold A B
    rw [show (2:ℝ)^((2*n+2*r)/j)*((T:ℝ)⁻¹*3^D)*3^r =
        ((2:ℝ)^((2*n+2*r)/j)*3^(r+D)) / T by rw [pow_add,div_eq_mul_inv]; ring]
    exact (div_le_iff₀ ht').mpr hx
  have hB : B*3^r ≤ 3^u := by
    refine le_trans ?_ hA
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (by positivity)
  refine ⟨I,I.biUnion R,poolCoef I R,A,B,hi,hmon,hI,
    fun p hp z _ hz => (hs' p hp z hz).1,hw,poolCoef_sum I R ht.ne',hA,hb,hB,?_⟩
  intro χ hχ
  rw [poolCoef_expand I R (fun p z => dualRemainder p M L a b z χ),
    norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hu χ hχ) (by positivity)

end Chowla02

/- SixPools.lean -/
/- Included proof from Chowla02 / PoolGrowth.lean -/
namespace Chowla02

def poolPrice (n : ℕ) := 8*(n+1)*(n+1)

theorem poolPrice_pos (n : ℕ) : 0 < poolPrice n := by
  unfold poolPrice
  positivity

/-- Use the same price for the t primes of degree j and the extra prime
of degree q. The smaller degree already pays for both supply conditions. -/
theorem poolBand_lower {n j q t : ℕ} {H : R3}
    (hj : 0 < j) (hjq : j < q) (hq : q ≤ n) (ht : t ≤ n)
    (hh : H ≠ 0) (hu : H.natDegree ≤ 10*n) (hb : 100*(n+1)*n ≤ 3^j) :
    3^(t*j+q) ≤ (poolPrice n)^(t+1) * (poolBand j q t H).card := by
  have hpack (d u : ℕ) (hd : j ≤ d) (hdn : d ≤ n) (hun : u ≤ n) :
      3^(u*d) ≤ (poolPrice n)^u * (goodProducts (primePool3 d) H u).card := by
    have hs : 100*(n+1)*d ≤ 3^d :=
      (Nat.mul_le_mul_left _ hdn).trans (hb.trans (Nat.pow_le_pow_right (by decide) hd))
    have hc : 8*d*(u+1) ≤ poolPrice n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 (hdn.trans (Nat.le_succ n))) (Nat.succ_le_succ hun)
    exact (poolGood (hj.trans_le hd) hh hu hun hs).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc u))
  have hq' := hpack q 1 hjq.le hq (by omega)
  rw [one_mul,pow_one] at hq'
  rw [pow_add, poolBand_card hjq, pow_succ (poolPrice n) t, mul_mul_mul_comm]
  exact Nat.mul_le_mul (hpack j t le_rfl (hjq.le.trans hq) ht) hq'

/-- Both fixed polynomial losses fit the same exponential allowance. -/
theorem poolGrowth (k l : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      2^l*(poolPrice n)^(l+1) ≤ 3^(n/mainDen k l) ∧ 100*(n+1)*n ≤ 3^(n/mainDen k l) := by
  let C := 2^l * 8^(l+1)
  let d := 2*(l+1)
  let L := mainDen k l * (d+1)
  let B := mainDen k l * (2+1)
  refine ⟨max ((C+2*L)*L) ((100+2*B)*B), ?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  constructor
  · rw [show poolPrice n = 8*(n+1)^2 by unfold poolPrice; ring,
      mul_pow, ← pow_mul, ← Nat.mul_assoc]
    exact divPoly C d (mainDen k l) n (mainDen_pos k l) h₁
  · refine le_trans ?_ (divPoly 100 2 (mainDen k l) n (mainDen_pos k l) h₂)
    rw [sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ n)

end Chowla02

/- Included proof from Chowla02 / PoolPrimes.lean -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def poolAxes (r : ℕ) (M L h : R3) : Finset R3 :=
  (primePool3 r).filter fun p => IsCoprime p (M*L*h)

theorem poolAxes_spec {r : ℕ} {M L h : R3}
    (hsg : ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic))) :
    (∀ p ∈ poolAxes r M L h, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧
      ¬p ∣ M*L*h) ∧ (∀ p ∈ poolAxes r M L h, p.Monic) ∧
      (poolAxes r M L h).card ≤ 3^r := by
  have hs (p : R3) (hp : p ∈ poolAxes r M L h) :=
    primePool3_spec r p (mem_filter.mp hp).1
  refine ⟨?_,fun p hp => (hs p hp).1,?_⟩
  · intro p hp
    obtain ⟨hm,hi,hd⟩ := hs p hp
    refine ⟨hi,hd,?_,hi.coprime_iff_not_dvd.mp (mem_filter.mp hp).2⟩
    rcases hsg with ⟨hM,hL|hL⟩ | ⟨hL,hM⟩
    · exact Or.inl ⟨hM.mul hm,Or.inl (hL.mul hm)⟩
    · exact Or.inl ⟨hM.mul hm,Or.inr (by simpa only [neg_mul] using hL.mul hm)⟩
    · exact Or.inr ⟨hL.mul hm,by simpa only [neg_mul] using hM.mul hm⟩
  · exact monic_axis_fiber_card (poolAxes r M L h)
      (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)
      (0 : V3 r →ₗ[ZMod 3] ZMod 3) 0 (Nat.zero_le _) (fun _ _ => rfl)

/-- Removing the prime factors of the fixed data costs at most half of
the original pool under the stated size hypothesis, including n = 0. -/
theorem poolAxes_count {r n : ℕ} {M L h : R3} (hr : 0 < r) (hh : M*L*h ≠ 0)
    (hu : (M*L*h).natDegree ≤ 10*n) (hb : 100*(n+1)*r ≤ 3^r) :
    3^r ≤ 8*r*(1+1)*(poolAxes r M L h).card := by
  have hloss : (primePool3 r).card ≤ (poolAxes r M L h).card + (M*L*h).natDegree/r := by
    refine prime_band_loss hr hh fun p hp => ?_
    obtain ⟨hm,hi,hd⟩ := primePool3_spec r p hp
    exact ⟨hm,hi,hd.ge⟩
  have hsize : 100*(n+1) ≤ 2*(primePool3 r).card := by
    apply (Nat.mul_le_mul_right_iff hr).mp
    exact (hb.trans (primePool3_card hr)).trans_eq (by ring)
  have hhalf : (primePool3 r).card ≤ 2*(poolAxes r M L h).card := by
    have := (Nat.div_le_self (M*L*h).natDegree r).trans hu
    omega
  calc
    _ ≤ 2*r*(primePool3 r).card := primePool3_card hr
    _ ≤ 2*r*(2*(poolAxes r M L h).card) := Nat.mul_le_mul_left _ hhalf
    _ = 4*r*(poolAxes r M L h).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Chowla02

/- Included proof from Chowla02 / PoolPairs.lean -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Ordered pairs of monic members of the two pools. -/
noncomputable def poolPairs (I J : Finset R3) : Finset MonicPair3 :=
  I.subtype Monic ×ˢ J.subtype Monic

theorem poolPairs_mem {I J : Finset R3} {z : MonicPair3} :
    z ∈ poolPairs I J ↔ z.1.val ∈ I ∧ z.2.val ∈ J := by
  rw [poolPairs, mem_product, mem_subtype, mem_subtype]

theorem poolPairs_card {I J : Finset R3}
    (hi : ∀ P ∈ I, P.Monic) (hj : ∀ P ∈ J, P.Monic) :
    (poolPairs I J).card = I.card*J.card := by
  rw [poolPairs, card_product, card_subtype, card_subtype,
    filter_true_of_mem hi, filter_true_of_mem hj]

theorem poolPairs_sum {I J : Finset R3}
    (hi : ∀ P ∈ I, P.Monic) (hj : ∀ P ∈ J, P.Monic) (F : R3 → R3 → ℂ) :
    (∑ z ∈ poolPairs I J, F z.1.val z.2.val) = ∑ x ∈ I, ∑ y ∈ J, F x y := by
  rw [poolPairs, sum_product]
  calc
    _ = ∑ x ∈ I.subtype Monic, ∑ y ∈ J, F x.val y :=
      sum_congr rfl fun x _ => sum_subtype_of_mem (s := J) (F x.val) hj
    _ = _ := sum_subtype_of_mem (s := I) (fun x => ∑ y ∈ J, F x y) hi

end Chowla02

/- Included proof from Chowla02 / PoolSupport.lean -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def poolExclude (M L h p : R3) := W (p*(M*L)) h * (M*L)

noncomputable def poolRows {r A B : ℕ} (s : BandSplit r A B) (M L h p : R3) :=
  poolPairs (poolBand s.j₁ s.q₁ s.t₁ (poolExclude M L h p))
    (poolBand s.j₂ s.q₂ s.t₂ (poolExclude M L h p))

noncomputable def poolRange (r : ℕ) :=
  ((basisBox (r+1)).filter fun P => P.Monic ∧ Irreducible P ∧ r/10 ≤ P.natDegree)

variable {n d e r : ℕ} {M L a b p h : R3} {z : MonicPair3}

theorem poolRange_mem {P : R3} (hm : P.Monic) (hi : Irreducible P)
    (hlo : r ≤ 10*P.natDegree) (hhi : 2*P.natDegree ≤ r) :
    P ∈ poolRange r := by
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr ?_,hm,hi,by omega⟩
  apply degree_le_natDegree.trans_lt
  exact WithBot.coe_lt_coe.mpr (by omega : P.natDegree < r+1)

theorem poolRows_support (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hz : z ∈ poolRows s M L h p) :
    (z.1.val ∈ bandProducts (poolRange r) ∧ z.2.val ∈ bandProducts (poolRange r)) ∧
    ShortBands n d e r M L p h z ∧ ¬z.1.val ∣ W (p*(M*L)) h ∧ ¬z.2.val ∣ W (p*(M*L)) h := by
  obtain ⟨hz₁,hz₂⟩ := poolPairs_mem.mp hz
  obtain ⟨_,hlt,hgap,hsep,_⟩ := s.ordered
  obtain ⟨_,hd₁,_,hc₁,hn₁,U,hu,hU⟩ := poolBand_spec (hlt.trans hgap) hz₁
  obtain ⟨_,hd₂,_,_,hn₂,V,hv,hV⟩ := poolBand_spec (hgap.trans hsep) hz₂
  have hu' (P : R3) (hp : P ∈ U) : P.Monic ∧ Irreducible P ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
    obtain ⟨hm,hi,he⟩ := hU P hp
    refine ⟨hm,hi,s.in_band ?_⟩
    rcases he with he|he <;> simp [he]
  have hv' (P : R3) (hp : P ∈ V) : P.Monic ∧ Irreducible P ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
    obtain ⟨hm,hi,he⟩ := hV P hp
    refine ⟨hm,hi,s.in_band ?_⟩
    rcases he with he|he <;> simp [he]
  have hsub (T : Finset R3)
      (ht : ∀ P ∈ T, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r) :
      T ⊆ poolRange r := by
    intro P hp
    obtain ⟨hm,hi,hl,hh⟩ := ht P hp
    exact poolRange_mem hm hi hl hh
  have hc : IsCoprime z.1.val (W (p*(M*L)) h * (M*L)) := hc₁
  exact ⟨⟨mem_image.mpr ⟨U,mem_powerset.mpr (hsub U hu'),hu.symm⟩,
    mem_image.mpr ⟨V,mem_powerset.mpr (hsub V hv'),hv.symm⟩⟩,
    ⟨U,V,hu,hv,hu',fun P hp => (hv' P hp).2.2.2,hd₁.trans s.left.symm,
      hd₂.trans s.right.symm,hc.of_mul_right_left⟩,
    fun hv => hn₁ (dvd_mul_of_dvd_left hv _),fun hv => hn₂ (dvd_mul_of_dvd_left hv _)⟩

theorem poolFamily (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hr : 100 ≤ r) (I : Finset R3) (M L h : R3) :
    BandFamily (I.biUnion (poolRows s M L h)) (poolRange r) (poolRange r) (r/10) := by
  refine ⟨by omega,fun _ hp => (mem_filter.mp hp).2,fun _ hp => (mem_filter.mp hp).2,?_⟩
  intro z hz
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hz
  exact (poolRows_support s hp).1
end Chowla02

/- Included proof from Chowla02 / PoolBasis.lean -/
namespace Chowla02
open Polynomial Finset

variable {n d e r : ℕ} {M L h p q : R3} {z : MonicPair3}

/-- The second component is a product of distinct primes of large degree. -/
theorem poolBasisY (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hz : z ∈ poolRows s M L h p) :
    ∃ V : Finset R3, z.2.val = (∏ P ∈ V,P) ∧
      ∀ P ∈ V, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree := by
  obtain ⟨_,_,_,_,_,V,hv,hV⟩ :=
    poolBand_spec (s.gap.trans s.sep) (poolPairs_mem.mp hz).2
  refine ⟨V,hv,fun P hp => ?_⟩
  obtain ⟨hm,hi,he⟩ := hV P hp
  refine ⟨hm,hi,(s.in_band ?_).1⟩
  rcases he with he|he <;> simp [he]

/-- The two disjoint degree bands give a separable product. Its prime
factors avoid both the axis and the low-degree frequency denominator. -/
theorem poolBasis (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hr : 100 ≤ r) (hi : Irreducible p) (hp : p.natDegree = r)
    (hq : q ≠ 0) (hd : q.natDegree ≤ 6*(r/1000))
    (hz : z ∈ poolRows s M L h p) :
    IsCoprime (z.1.val*z.2.val) (derivative (z.1.val*z.2.val)) ∧
    IsCoprime (z.1.val*z.2.val) (M*L) ∧
    IsCoprime (z.1.val*z.2.val) (p*q) ∧
    IsCoprime (z.1.val*z.2.val) (W (M*L*p) h) ∧ IsCoprime z.1.val z.2.val := by
  obtain ⟨hz₁,hz₂⟩ := poolPairs_mem.mp hz
  obtain ⟨_,hlt,hgap,hsep,_⟩ := s.ordered
  obtain ⟨_,_,hs₁,hc₁,_,U,hu,hU⟩ := poolBand_spec (hlt.trans hgap) hz₁
  obtain ⟨_,_,hs₂,hc₂,_,V,hv,hV⟩ := poolBand_spec (hgap.trans hsep) hz₂
  have hZY : IsCoprime z.1.val z.2.val := by
    rw [hu,hv]
    refine IsCoprime.prod_left fun P hP => IsCoprime.prod_right fun Q hQ => ?_
    obtain ⟨hmP,hiP,heP⟩ := hU P hP
    obtain ⟨hmQ,hiQ,heQ⟩ := hV Q hQ
    apply hiP.coprime_iff_not_dvd.mpr
    intro hdiv
    have he := eq_of_monic_of_associated hmP hmQ (hiP.associated_of_dvd hiQ hdiv)
    rw [he] at heP
    omega
  have hsep' : IsCoprime (z.1.val*z.2.val) (derivative (z.1.val*z.2.val)) :=
    PerfectField.separable_iff_squarefree.mpr
      (squarefree_mul_iff.mpr ⟨hZY.isRelPrime,hs₁,hs₂⟩)
  have hc : IsCoprime (z.1.val*z.2.val) (W (p*(M*L)) h * (M*L)) := hc₁.mul_left hc₂
  refine ⟨hsep',hc.of_mul_right_right,?_,?_,hZY⟩
  · have hunit (P : R3) (hP : Irreducible P)
        (he : P.natDegree ∈ ({s.j₁,s.j₂,s.q₁,s.q₂} : Finset ℕ)) : IsCoprime P (p*q) := by
      obtain ⟨hlo,hhi⟩ := s.in_band he
      have hcop := resSmall_irreducible hP.ne_zero hi (by omega)
      exact hcop.symm.mul_right (resSmall_irreducible hq hP (by omega))
    rw [hu,hv]
    apply IsCoprime.mul_left
    · refine IsCoprime.prod_left fun P hP => ?_
      obtain ⟨_,hir,he⟩ := hU P hP
      apply hunit P hir
      rcases he with he|he <;> simp [he]
    · refine IsCoprime.prod_left fun P hP => ?_
      obtain ⟨_,hir,he⟩ := hV P hP
      apply hunit P hir
      rcases he with he|he <;> simp [he]
  · rw [mul_comm (M*L) p]
    exact hc.of_mul_right_left

end Chowla02

/- SixSupply.lean -/
/- Included proof from Chowla02 / PoolSize.lean -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r l u : ℕ} {M L h : R3}

/-- Count both extra primes as well as the repeated degrees. -/
theorem poolSize_counts (H : Window n d e r) (hr : 100 ≤ r)
    (hl : 2*n+2*r ≤ l*(r/10))
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    s.t₁+s.t₂+2 ≤ l ∧ s.t₁+s.t₂+2 ≤ n := by
  have hw : Window.wideA n d e r + Window.wideV d e r ≤ n := by
    rw [H.wide_total.1,H.witness.2.2.1]
    have hb := H.budget
    unfold Window.s Window.m Window.Δ
    omega
  have hc := s.counts.2.2.trans (Nat.mul_le_mul_left 10 hw)
  have hq : (s.t₁+s.t₂+2)*(r/10) ≤ n := by
    apply (Nat.mul_le_mul_left_iff (by decide : 0 < 10)).mp
    rw [mul_comm 10 ((s.t₁+s.t₂+2)*(r/10)),mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self r 10)).trans hc
  refine ⟨(Nat.mul_le_mul_right_iff (by omega : 0 < r/10)).mp
    (hq.trans ((show n ≤ 2*n+2*r by omega).trans hl)), ?_⟩
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < r/10)).trans hq

/-- Each admissible axis retains enough pairs after the fixed determinant
and the coefficients of the two rows have been excluded. -/
theorem poolSize_row (H : Window n d e r) (hr : 100 ≤ r)
    (hl : 2*n+2*r ≤ l*(r/10)) (hb : 100*(n+1)*n ≤ 3^(r/10))
    (hm : M ≠ 0) (hL : L ≠ 0) (he : M.natDegree = e) (hd : L.natDegree = d)
    (hh' : h.natDegree ≤ n)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (p : R3) (hp : p ∈ poolAxes r M L h) :
    3^poolDegree n d e r ≤ (poolPrice n)^l * (poolRows s M L h p).card := by
  obtain ⟨hp₀,hpc⟩ := mem_filter.mp hp
  obtain ⟨_,hi,hpr⟩ := primePool3_spec r p hp₀
  have hdet := axis_det_ne_zero (M := M) (L := L) (h := h) hi (hi.coprime_iff_not_dvd.mp hpc)
  have hne : poolExclude M L h p ≠ 0 := mul_ne_zero hdet (mul_ne_zero hm hL)
  have hwindow := H.budget
  have hu : (poolExclude M L h p).natDegree ≤ 10*n := by
    unfold poolExclude
    apply natDegree_mul_le.trans
    have h₁ := axis_det_degree p M L h
    have h₂ : (M*L).natDegree ≤ M.natDegree + L.natDegree := natDegree_mul_le
    omega
  obtain ⟨hc,ht⟩ := poolSize_counts H hr hl s
  obtain ⟨hj,hstep,hgap,hsep,hq⟩ := s.ordered
  have hj₁ := hstep.trans hgap
  have hj₂ := hgap.trans hsep
  have h₁ := poolBand_lower (t := s.t₁) (by omega) hj₁ (by omega) (by omega) hne hu
    (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h₂ := poolBand_lower (t := s.t₂) (by omega) hj₂ (by omega) (by omega) hne hu
    (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hprod := Nat.mul_le_mul h₁ h₂
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add] at hprod
  have hw : poolDegree n d e r = s.t₁*s.j₁+s.q₁+(s.t₂*s.j₂+s.q₂) :=
    congrArg₂ Nat.add s.left s.right
  rw [hw, poolRows, poolPairs_card
    (fun _ hz => (poolBand_spec hj₁ hz).1) (fun _ hz => (poolBand_spec hj₂ hz).1)]
  exact hprod.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poolPrice_pos n) (by omega)))

theorem poolSize (H : Window n d e r) (hr : 100 ≤ r) (hl : 2*n+2*r ≤ l*(r/10))
    (hb : 100*(n+1)*n ≤ 3^(r/10)) (hcost : 2^l*(poolPrice n)^(l+1) ≤ 3^u)
    (hm : M ≠ 0) (hL : L ≠ 0) (hh : h ≠ 0) (he : M.natDegree = e)
    (hd : L.natDegree = d) (hh' : h.natDegree ≤ n)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    2^((2*n+2*r)/(r/10))*3^(r+poolDegree n d e r) ≤
      3^u*poolTotal (poolAxes r M L h) (poolRows s M L h) := by
  let I := poolAxes r M L h
  let R := poolRows s M L h
  have hwindow := H.budget
  have hrn : r ≤ n := by omega
  have hne := mul_ne_zero (mul_ne_zero hm hL) hh
  have hu : (M*L*h).natDegree ≤ 10*n := by
    rw [natDegree_mul (mul_ne_zero hm hL) hh, natDegree_mul hm hL]
    omega
  have hs : 100*(n+1)*r ≤ 3^r :=
    (Nat.mul_le_mul_left _ hrn).trans (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hax : 3^r ≤ poolPrice n * I.card := by
    refine (poolAxes_count H.pos hne hu hs).trans (Nat.mul_le_mul_right _ ?_)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (hrn.trans (Nat.le_succ n))) (by omega)
  have hsum : I.card * 3^poolDegree n d e r ≤ poolPrice n ^ l * poolTotal I R := by
    have hrow := sum_le_sum (s := I) (poolSize_row H hr hl hb hm hL he hd hh' s)
    rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at hrow
    exact hrow
  have htotal : 3^(r+poolDegree n d e r) ≤ poolPrice n ^ (l+1) * poolTotal I R := by
    rw [pow_add,pow_succ']
    refine (Nat.mul_le_mul_right _ hax).trans ?_
    rw [mul_assoc, mul_assoc (poolPrice n)]
    exact Nat.mul_le_mul_left _ hsum
  have hdiv : (2*n+2*r)/(r/10) ≤ l :=
    (Nat.mul_le_mul_right_iff (by omega : 0 < r/10)).mp ((Nat.div_mul_le_self _ _).trans hl)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdiv) htotal).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hcost

end Chowla02
