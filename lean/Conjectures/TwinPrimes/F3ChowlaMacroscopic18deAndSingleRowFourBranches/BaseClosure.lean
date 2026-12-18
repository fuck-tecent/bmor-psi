import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseReduction
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseRows

/- Task02Family -/
/- PoolPairs -/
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

/- PoolPrimes -/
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

/- PoolGrowth -/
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

/- PoolSupport -/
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

/- PoolSize -/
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

/- PoolAxis -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {n d e r : ℕ} {M L a b h p q : R3}

theorem poolMonicOr (hq : q ≠ 0) : q.Monic ∨ (-q).Monic := by
  have hq' := leadingCoeff_ne_zero.mpr hq
  have hf : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ -x = 1 := by decide
  simp only [Monic, leadingCoeff_neg]
  exact hf _ hq'

theorem poolNormalize (H : Window n d e r) (hr : 100 ≤ r)
    (χ : AddChar (V3 (n-d-e)) ℂ) (hn : q ≠ 0) (hd : q.natDegree ≤ 6*(r/1000))
    (hχ : ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
        x.val = q*v) → χ x = 1) :
    ∃ Q : R3, Q.Monic ∧ Q.natDegree ≤ 6*(r/1000) ∧
      ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (Window.m n d e r) (r/1000) ∧
        x.val = Q^3*v) → χ x = 1 := by
  have hc := resLength_cube χ (resLength_window H hr rfl hd).1 hχ
  rcases poolMonicOr hn with hm|hm
  · exact ⟨q,hm,hd,hc⟩
  refine ⟨-q,hm,by simpa using hd,?_⟩
  rintro x ⟨v,hv,hx⟩
  exact hc x ⟨-v,by simpa using hv,by rw [hx]; ring⟩

/-- A single-axis bound, with a monic annihilating multiplier. -/
def PoolGoal : Prop :=
  ∀ {n d e r : ℕ}, Window n d e r → e ≤ d → 100 ≤ r → 200*n ≤ r*r →
    ∀ (M L a b h p q : R3), M.natDegree = e → L.natDegree = d →
    M ≠ 0 → L ≠ 0 → a.natDegree ≤ n-d-e+M.natDegree → M*b-L*a=h →
    p.Monic → Irreducible p → p.natDegree = r → ¬p ∣ M*L*h →
    q.Monic → q.natDegree ≤ 6*(r/1000) →
    ∀ χ : AddChar (V3 (n-d-e)) ℂ,
    (∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (Window.m n d e r) (r/1000) ∧
        x.val = q^3*v) → χ x = 1) →
    ∀ s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r),
    ‖∑ z ∈ poolRows s M L h p, dualRemainder p M L a b z χ‖ * 3^r ≤ (3:ℝ)^poolDegree n d e r

theorem poolCancel (G : PoolGoal) (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hm : M.natDegree = e) (hl : L.natDegree = d)
    (hsg : ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic)))
    (hM : M ≠ 0) (hL : L ≠ 0) (ha : a.natDegree ≤ n-d-e+M.natDegree)
    (hab : M*b-L*a=h) (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    PoolCancellation n d e r M L a b (poolAxes r M L h) (poolRows s M L h) := by
  intro χ hχ
  obtain ⟨q,hq,hd,hv⟩ := hχ
  obtain ⟨Q,hQ,hQd,hc⟩ := poolNormalize H hr χ hq hd hv
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := h) hsg
  apply le_of_mul_le_mul_right _ (show 0 < (3:ℝ)^r by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ ((3:ℝ)^poolDegree n d e r) ?_) ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    exact G H he hr hs M L a b h p Q hm hl hM hL ha hab (hmon p hp) hir hpr hph hQ hQd χ hc s
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

end Chowla02

/- PoolActual -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem joint_of_pool (G : PoolGoal) : JointSupply := by
  intro k l _ hl
  obtain ⟨n₀,hg⟩ := poolGrowth k l
  refine ⟨n₀,?_⟩
  intro n d e r hn H he hr hs hk hlen S M L a b h hS hm hd hsg _ hh _ hab hf
  obtain ⟨hcost,hbudget⟩ := hg n hn
  have hsmall := (mainGain H hk hl rfl).2
  have hb := hbudget.trans (Nat.pow_le_pow_right (by decide)
    (show n/mainDen k l ≤ r/10 by omega))
  have hM : M ≠ 0 := by
    rcases hsg with ⟨h₁,_⟩|⟨_,h₁⟩
    · exact h₁.ne_zero
    exact neg_ne_zero.mp h₁.ne_zero
  have hL : L ≠ 0 := by
    rcases hsg with ⟨_,h₁|h₁⟩|⟨h₁,_⟩
    · exact h₁.ne_zero
    · exact neg_ne_zero.mp h₁.ne_zero
    exact h₁.ne_zero
  let x := (X : R3)^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hh' : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le hm.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hd.le (hf x hx).2.1.le).trans (by omega)
  have ha : a.natDegree ≤ n-d-e+M.natDegree := by
    have hx' : x.natDegree = n-d-e := natDegree_X_pow _
    have := H.degree_lt
    rw [show a = M*x+a-M*x by ring]
    exact (natDegree_sub_le _ _).trans (max_le ((hf x hx).2.1.le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  let s := H.wideSplit hr
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := h) hsg
  exact poolControl H hm hd hM hL hab hf hi hmon hcard
    (poolFamily s hr _ M L h) (fun _ _ _ hz => (poolRows_support s hz).2)
    (poolSize H hr hlen hb hcost hM hL hh hm hd hh' s)
    (poolCancel G H he hr hs hm hd hsg hM hL ha hab s)

theorem task02_of_pool (h : PoolGoal) : Task02 :=
  task02_of_joint (joint_of_pool h)

end Chowla02

/- PoolBasis -/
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

/- PoolBoundary -/
namespace Chowla02
open Polynomial

variable {Q Q' R R' V V' U U' M q a : R3} {n j N : ℕ}

/-- Normalize the first affine form by a simultaneous change of sign.
This preserves both auxiliary solutions and the boundary congruences. -/
theorem poolBoundary (hQ : Q.Monic) (hQ' : Q'.Monic) (hM : M ≠ 0) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (M*q^3) (Q^2*R)) (hc' : IsCoprime (M*q^3) (Q'^2*R'))
    (hU : Q^2 ∣ M*q^3*U - (M*X^N+a)) (hU' : Q'^2 ∣ M*q^3*U' - (M*X^N+a))
    (hV : R ∣ V) (hV' : R' ∣ V') (ha : a.natDegree ≤ N + M.natDegree)
    (h : BoundaryEq (M*q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (V3 N) ℂ) :
    res3 (Q^2) ((V /ₘ R)*U) = res3 (Q'^2) ((V' /ₘ R')*U') ∧
    (resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ) := by
  rcases poolMonicOr hM with hm | hm
  · exact boundary_joint hQ hQ' hm hq hR hR' hc hc' hU hU' hV hV' ha h χ
  have hflip (x : R3) : -M*q^3*x - (-M*X^N + -a) =
      -(M*q^3*x - (M*X^N+a)) := by ring
  refine boundary_joint (a := -a) (n := n) (j := j) hQ hQ' hm hq hR hR'
    ?_ ?_ ?_ ?_ hV hV' ?_ ?_ χ
  · rw [neg_mul]; exact hc.neg_left
  · rw [neg_mul]; exact hc'.neg_left
  · rw [hflip]; exact dvd_neg.mpr hU
  · rw [hflip]; exact dvd_neg.mpr hU'
  · simpa only [natDegree_neg] using ha
  · exact h.of_dvd (by rw [neg_mul]; exact neg_dvd.mpr (dvd_refl _))

theorem poolUnit {Z Y M p q : R3} (hi : Irreducible p)
    (hp : ¬p ∣ M) (hq : ¬p ∣ q) (hc : IsCoprime (Z*Y) (M*q)) :
    IsCoprime (M*q^3) ((Z*Y)^2*(p*Y)) := by
  have hz : IsCoprime (Z*Y) (M*q^3) :=
    hc.of_mul_right_left.mul_right hc.of_mul_right_right.pow_right
  have hu : IsCoprime p (M*q^3) :=
    (hi.coprime_iff_not_dvd.mpr hp).mul_right (hi.coprime_iff_not_dvd.mpr hq).pow_right
  exact hz.symm.pow_right.mul_right (hu.symm.mul_right hz.of_mul_left_right.symm)

end Chowla02

/- Task02Closure -/
/- PoolTrim -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Remove the factors of the modulus common to both coefficients.
The residual support is recorded as a set of monic irreducibles. -/
structure PoolTrim (Y : R3) (t : R3 × R3) (U : R3) (T : Finset R3) (c : R3 × R3) : Prop where
  monic : U.Monic
  primes : ∀ P ∈ T, P.Monic ∧ Irreducible P
  factor : Y = U * ∏ P ∈ T, P
  cop : IsCoprime (∏ P ∈ T, P) U
  scale : t = (U*c.1, U*c.2)
  primitive : ∀ P ∈ T, ¬ P ∣ c.1 ∨ ¬ P ∣ c.2

variable {Y U U' P : R3} {S T T' : Finset R3} {t c c' : R3 × R3}

theorem poolTrim_exact (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hY : Y = ∏ P ∈ S, P) (t : R3 × R3) :
    let I := S.filter fun P => P ∣ t.1 ∧ P ∣ t.2
    ∃ c : R3 × R3, PoolTrim Y t (∏ P ∈ I, P) (S \ I) c := by
  intro I
  obtain ⟨_,_,hy,hu,_,hc,f,g,hf,hg,hr⟩ := countTrim_split hS hY t.1 t.2
  exact ⟨(f,g),hu,fun P hp => hS P (mem_sdiff.mp hp).1,hy,hc.symm,Prod.ext hf hg,hr⟩

theorem poolTrim (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hY : Y = ∏ P ∈ S, P) (t : R3 × R3) :
    ∃ (U : R3) (T : Finset R3) (c : R3 × R3), T ⊆ S ∧ PoolTrim Y t U T c := by
  obtain ⟨c,hc⟩ := poolTrim_exact hS hY t
  exact ⟨_,_,c,sdiff_subset,hc⟩

/-- Membership in the residual support is intrinsic to the original input. -/
theorem PoolTrim.mem_iff (h : PoolTrim Y t U T c) :
    P ∈ T ↔ P.Monic ∧ Irreducible P ∧ P ∣ Y ∧ (¬ P ∣ t.1 ∨ ¬ P ∣ t.2) := by
  constructor
  · intro hp
    have hd : P ∣ ∏ Q ∈ T, Q := dvd_prod_of_mem (fun Q => Q) hp
    have hc := h.cop.of_isCoprime_of_dvd_left hd
    refine ⟨(h.primes P hp).1, (h.primes P hp).2, ?_, ?_⟩
    · rw [h.factor]
      exact hd.mul_left _
    · rw [h.scale]
      exact (h.primitive P hp).imp (fun hn hu => hn (hc.dvd_of_dvd_mul_left hu))
        (fun hn hu => hn (hc.dvd_of_dvd_mul_left hu))
  · rintro ⟨hm,hi,hy,ht⟩
    have hn : ¬ P ∣ U := by
      intro hu
      rw [h.scale] at ht
      exact ht.elim (fun h₁ => h₁ (hu.mul_right _)) (fun h₂ => h₂ (hu.mul_right _))
    rw [h.factor] at hy
    obtain ⟨Q,hq,hpq⟩ := hi.prime.exists_mem_finset_dvd ((hi.prime.dvd_or_dvd hy).resolve_left hn)
    obtain ⟨hqm,hqi⟩ := h.primes Q hq
    have he := eq_of_monic_of_associated hm hqm (hi.associated_of_dvd hqi hpq)
    exact he.symm ▸ hq

theorem poolTrim_unique (h : PoolTrim Y t U T c) (h' : PoolTrim Y t U' T' c') :
    U = U' ∧ T = T' ∧ c = c' := by
  have hT : T = T' := by
    ext P
    exact h.mem_iff.trans h'.mem_iff.symm
  subst T'
  have hm : (∏ P ∈ T, P).Monic := monic_prod_of_monic T _ fun P hp => (h.primes P hp).1
  have hU : U = U' := mul_right_cancel₀ hm.ne_zero (h.factor.symm.trans h'.factor)
  subst U'
  have he := h.scale.symm.trans h'.scale
  exact ⟨rfl,rfl,Prod.ext (mul_left_cancel₀ h.monic.ne_zero (congrArg Prod.fst he))
    (mul_left_cancel₀ h.monic.ne_zero (congrArg Prod.snd he))⟩

/-- Map from the three summation parameters back to the modulus and pair. -/
noncomputable def poolTrimJoin (z : R3 × Finset R3 × (R3 × R3)) : R3 × (R3 × R3) :=
  (z.1 * ∏ P ∈ z.2.1, P, (z.1*z.2.2.1,z.1*z.2.2.2))

theorem poolTrim_injective :
    Set.InjOn poolTrimJoin {z | PoolTrim (poolTrimJoin z).1 (poolTrimJoin z).2 z.1 z.2.1 z.2.2} := by
  intro a ha b hb he
  change PoolTrim (poolTrimJoin a).1 (poolTrimJoin a).2 a.1 a.2.1 a.2.2 at ha
  rw [he] at ha
  obtain ⟨hu,ht,hc⟩ := poolTrim_unique ha hb
  exact Prod.ext hu (Prod.ext ht hc)

end Chowla02

/- PoolIntrinsic -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

/-- The supported primes at which both the value and its derivative vanish. -/
noncomputable def poolDiv (S : Finset R3) (V : R3) : R3 :=
  ∏ P ∈ S.filter (fun P => P ∣ V ∧ P ∣ derivative V), P

variable {S : Finset R3} {Y E K P : R3}

theorem poolDiv_monic (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (V : R3) :
    (poolDiv S V).Monic :=
  monic_prod_of_monic _ _ fun P hp => (hS P (mem_filter.mp hp).1).1

theorem poolDiv_dvd (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hY : Y = ∏ P ∈ S, P) (V : R3) : poolDiv S V ∣ Y := by
  unfold poolDiv
  refine varShared_prod_dvd (fun P hp => hS P (mem_filter.mp hp).1) ?_
  intro P hp
  rw [hY]
  exact dvd_prod_of_mem (fun Q => Q) (mem_filter.mp hp).1

/-- Cramer's rule recovers the two cubed coefficients modulo P. Primality
removes the cubes without requiring any separability assumption on V. -/
theorem poolDiv_iff (hi : Irreducible P) (hw : IsCoprime P (W E K))
    (t : R3 × R3) :
    (P ∣ basisValue E K t ∧ P ∣ derivative (basisValue E K t)) ↔
      (P ∣ t.1 ∧ P ∣ t.2) := by
  constructor
  · rintro ⟨hv,hd⟩
    have h₁ : basisValue E K t * derivative K - derivative (basisValue E K t) * K =
        W E K * t.1^3 := by
      rw [basisValue_deriv, basisValue, W, hasseDeriv_one]
      ring
    have h₂ : E * derivative (basisValue E K t) - derivative E * basisValue E K t =
        W E K * t.2^3 := by
      rw [basisValue_deriv, basisValue, W, hasseDeriv_one]
      ring
    have ha := dvd_sub (hv.mul_right (derivative K)) (hd.mul_right K)
    have hb := dvd_sub (hd.mul_left E) (hv.mul_left (derivative E))
    rw [h₁] at ha
    rw [h₂] at hb
    exact ⟨hi.prime.dvd_of_dvd_pow (hw.dvd_of_dvd_mul_left ha),
      hi.prime.dvd_of_dvd_pow (hw.dvd_of_dvd_mul_left hb)⟩
  · rintro ⟨ha,hb⟩
    have ha' : P ∣ t.1^3 := dvd_pow ha (by decide)
    have hb' : P ∣ t.2^3 := dvd_pow hb (by decide)
    rw [basisValue_deriv, basisValue]
    exact ⟨dvd_add (ha'.mul_right _) (hb'.mul_right _),
      dvd_add (ha'.mul_right _) (hb'.mul_right _)⟩

theorem poolIntrinsic (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hY : Y = ∏ P ∈ S, P) (hw : IsCoprime (W E K) Y) (t : R3 × R3) :
    ∃ T c, T ⊆ S ∧ PoolTrim Y t (poolDiv S (basisValue E K t)) T c := by
  have he : (S.filter fun P => P ∣ basisValue E K t ∧ P ∣ derivative (basisValue E K t)) =
      S.filter fun P => P ∣ t.1 ∧ P ∣ t.2 := by
    refine filter_congr fun P hp => ?_
    have hd : P ∣ Y := by rw [hY]; exact dvd_prod_of_mem (fun Q => Q) hp
    exact poolDiv_iff (hS P hp).2 (hw.symm.of_isCoprime_of_dvd_left hd) t
  obtain ⟨c,hc⟩ := poolTrim_exact hS hY t
  unfold poolDiv
  rw [he]
  exact ⟨_,c,sdiff_subset,hc⟩

end Chowla02

/- PoolExtend -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {R E F : R3} {l w m δ r v x y : ℕ}

theorem poolFiber_self (hr : R ≠ 0) (m δ : ℕ) (E : R3) :
    E ∈ boundFiber R m δ E := by
  rw [boundFiber_mem hr]
  simp

theorem poolFiber_eq (hr : R ≠ 0) (hm : E ∈ boundFiber R m δ F) :
    boundFiber R m δ E = boundFiber R m δ F := by
  obtain ⟨hd,he⟩ := (boundFiber_mem hr _ _ _ _).mp hm
  ext G
  rw [boundFiber_mem hr, boundFiber_mem hr, ← mem_degreeLT, ← mem_degreeLT]
  have he' : E-F ∈ V3 (m-δ) := mem_degreeLT.mpr he
  constructor
  · rintro ⟨h,k⟩
    rw [← sub_add_sub_cancel G E F]
    exact ⟨dvd_add h hd, (V3 _).add_mem k he'⟩
  rintro ⟨h,k⟩
  rw [show G-E = (G-F)-(E-F) by ring]
  exact ⟨dvd_sub h hd, (V3 _).sub_mem k he'⟩

/-- If a row ever occurs on a fibre, its boundary coefficient applies
to every admissible pair of columns on that fibre, including zeros. -/
def PoolLink (l w δ : ℕ) (R : R3) (Z : CrtBase) (i : CrtIndex) (I : Finset R3)
    (A : R3 → R3 → Prop) (f : R3 → R3 → ℂ) : Prop :=
  ∀ E K, A E K → f E K ≠ 0 →
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      ∀ E' ∈ boundFiber R (l+1) δ E, ∀ K' ∈ boundFiber R (w+1) δ K, A E' K' →
        f E' K' = z * crtValue Z I i.1 E' K'

theorem poolExtend (hr : R ≠ 0) (Z : CrtBase) (S : Finset CrtIndex)
    (I : CrtIndex → Finset R3) (A : R3 → R3 → Prop)
    (f : CrtIndex → R3 → R3 → ℂ)
    (hv : ∀ i ∈ S, CrtValid r v x y Z R i (I i))
    (hc : ∀ i ∈ S, PoolLink l w δ R Z i (I i) A (f i)) :
    ∃ G : R3 × R3 → ℂ, (∀ E K, A E K → G (E,K) = ∑ i ∈ S, f i E K) ∧
      ∀ X Y, CrtSeriesOn r v x y l w δ R X Y G := by
  have h (i : CrtIndex) (B C : Finset R3) :
      ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (i ∈ S →
        ∀ E ∈ B, ∀ K ∈ C, A E K →
          B = boundFiber R (l+1) δ E → C = boundFiber R (w+1) δ K →
          f i E K = z * crtValue Z (I i) i.1 E K) := by
    by_cases ht : i ∈ S ∧ ∃ E ∈ B, ∃ K ∈ C, A E K ∧
        B = boundFiber R (l+1) δ E ∧ C = boundFiber R (w+1) δ K ∧ f i E K ≠ 0
    · obtain ⟨hi,E,_,K,_,ha,hb,hd,hn⟩ := ht
      obtain ⟨z,hz,he⟩ := hc i hi E K ha hn
      subst B C
      exact ⟨z,hz,fun _ E' hE K' hK ha' _ _ => he E' hE K' hK ha'⟩
    refine ⟨0,by simp,?_⟩
    intro hi E hE K hK ha hb hd
    rw [zero_mul]
    exact by_contra fun hn => ht ⟨hi,E,hE,K,hK,ha,hb,hd,hn⟩
  let c (B C : Finset R3) (i : CrtIndex) := (h i B C).choose
  let G (t : R3 × R3) := crtSeries Z S I
    (c (boundFiber R (l+1) δ t.1) (boundFiber R (w+1) δ t.2)) t.1 t.2
  refine ⟨G,?_,?_⟩
  · intro E K ha
    exact sum_congr rfl fun i hi => ((h i _ _).choose_spec.2 hi
      E (poolFiber_self hr _ _ _) K (poolFiber_self hr _ _ _) ha rfl rfl).symm
  intro X Y
  refine ⟨Z,S,I,c (boundFiber R (l+1) δ X) (boundFiber R (w+1) δ Y),hv,
    fun i _ => (h i _ _).choose_spec.1,?_⟩
  intro E hE K hK
  simp only [G,poolFiber_eq hr hE,poolFiber_eq hr hK]

end Chowla02

/- PoolColumns -/
namespace Chowla02
open Polynomial Finset Window

noncomputable def poolMod (p M q : R3) := (p*(M*q^3))^2

theorem poolMod_cost {p M q : R3} {r e : ℕ} (hp : p.Monic) (hrp : p.natDegree = r)
    (hm : M ≠ 0) (he : M.natDegree = e) (hq : q.Monic) (n d k : ℕ) :
    poolMod p M q ≠ 0 ∧
      boundDelta n d e r k + (poolMod p M q).natDegree = boundCost n d e r k q.natDegree := by
  have hu := mul_ne_zero hm (hq.pow 3).ne_zero
  refine ⟨pow_ne_zero 2 (mul_ne_zero hp.ne_zero hu),?_⟩
  rw [poolMod,natDegree_pow,natDegree_mul hp.ne_zero hu,
    natDegree_mul hm (hq.pow 3).ne_zero,natDegree_pow,hrp,he,boundCost]
  omega

private theorem poolColumns_param {v : R3} {m l j N : ℕ}
    (h : m+j = N) (hv : v ∈ basisBox ((m+2-l)/3)) :
    v = 0 ∨ 3*v.natDegree+l+j < N := by
  by_cases hz : v = 0
  · exact Or.inl hz
  have := (natDegree_lt_iff_degree_lt hz).mpr ((basisBox_mem _ _).mp hv)
  exact Or.inr (by omega)

private theorem poolColumns_fiber {p M q F G : R3} {m δ : ℕ}
    (hmod : poolMod p M q ≠ 0) (hg : G ∈ boundFiber (poolMod p M q) m δ F) :
    (F-G).degree < ↑(m-δ) ∧ (M*q^3)^2 ∣ F-G ∧ p ∣ F-G := by
  obtain ⟨hd,hdeg⟩ := (boundFiber_mem hmod _ _ _ _).mp hg
  have hfg := dvd_sub_comm.mp hd
  have h₁ : (M*q^3)^2 ∣ poolMod p M q := pow_dvd_pow_of_dvd (dvd_mul_left _ p) 2
  have h₂ : p ∣ poolMod p M q := by
    rw [poolMod,sq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨?_,h₁.trans hfg,h₂.trans hfg⟩
  rw [← neg_sub G F,degree_neg]
  exact hdeg

/-- Within two fixed column fibers, the boundary data and the divisibility
test at the axis are unchanged for every allowed coefficient pair. -/
theorem poolColumns {n d e r k l w : ℕ} {p M q Y E K E' K' : R3} {t : R3 × R3}
    (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000)
    (hq : q.Monic) (hd : q.natDegree ≤ 6*k) (hY : Y.Monic) (hdy : Y.natDegree = wideV d e r)
    (hp : p.Monic) (hrp : p.natDegree = r)
    (hz : (W E K).Monic) (hz' : (W E' K').Monic)
    (hdz : (W E K).natDegree = wideA n d e r) (hdz' : (W E' K').natDegree = wideA n d e r)
    (hE : E.natDegree = l) (hK : K.natDegree = w)
    (hE' : E'.natDegree = l) (hK' : K'.natDegree = w)
    (hsum : l+w = wideA n d e r+1)
    (he' : E' ∈ boundFiber (poolMod p M q) (l+1) (boundDelta n d e r k) E)
    (hk' : K' ∈ boundFiber (poolMod p M q) (w+1) (boundDelta n d e r k) K)
    (ht : t ∈ basisParams E K (wideLen n d e r k)) (hm : M ≠ 0) :
    BoundaryEq (M*q^3) ((W E K*Y)^2*(p*Y)) ((W E' K'*Y)^2*(p*Y))
      (basisValue E K t) (basisValue E' K' t)
      (2*(wideA n d e r+wideV d e r)+(p*Y).natDegree)
      (resLength r (m n d e r) k) (n-d-e) ∧
    (p ∣ basisValue E K t ↔ p ∣ basisValue E' K' t) := by
  have hmod := (poolMod_cost hp hrp hm rfl hq n d k).1
  obtain ⟨hDE,hmE,hiE⟩ := poolColumns_fiber hmod he'
  obtain ⟨hDK,hmK,hiK⟩ := poolColumns_fiber hmod hk'
  refine ⟨?_,boundJet_dvd_iff hiE hiK t.1 t.2⟩
  have hδ : boundDelta n d e r k ≤ wideA n d e r :=
    (H.boundWindow_delta hr hk).2.trans ((by omega : r ≤ 3*r).trans H.wide_total.2.1)
  have hj := (resLength_window H hr hk hd).2.1
  have hN : boundDelta n d e r k + resLength r (m n d e r) k = n-d-e+1 := by
    unfold boundDelta
    omega
  have hwide : n-d-e+1 < 2*(wideA n d e r+wideV d e r) := by
    rw [H.wide_total.1,H.witness.2.2.1]
    have hm₁ := H.rounding.2.2.2.1
    have hm₂ := H.rounding.2.2.2.2.1
    omega
  have hlen : wideLen n d e r k + resLength r (m n d e r) k =
      2*(wideA n d e r+wideV d e r)+(p*Y).natDegree := by
    rw [wideLen,natDegree_mul hp.ne_zero hY.ne_zero,hrp,hdy]
    omega
  rw [basisParams,mem_product,hE,hK] at ht
  exact boundary_columns hY (hp.mul hY) hz hz' hdz hdz' hE.le hK.le hE'.le hK'.le
    hDE hDK hmE hmK hsum.symm hδ (by omega) (by rw [hdy]) (by omega)
    (poolColumns_param hlen ht.1) (poolColumns_param hlen ht.2)

end Chowla02

/- PoolSingle -/
namespace Chowla02
open Finset
open scoped Classical

/-- A coefficient box of length zero forces the second coordinate to
vanish. Retain the first coordinate and the modulus, extending by zero
to the product of the two ranges. -/
theorem poolSingle {r x : ℕ} {E K : R3} (S : Finset CrtIndex) (f : CrtIndex → ℂ)
    (hs : ∀ i ∈ S, i.1 ∈ basisBox x ×ˢ basisBox 0 ∧ bandEligible r i.2)
    (hn : ∀ i ∈ S, ‖f i‖ ≤ 1)
    (hd : ∀ i ∈ S, f i ≠ 0 → basisValue E K i.1 ≠ 0 ∧ i.2 ∣ basisValue E K i.1) :
    ∃ (A : Finset R3) (φ : R3 × R3 → ℂ), (∀ Y ∈ A, bandEligible r Y) ∧
      (∀ p ∈ basisBox x ×ˢ A, φ p ≠ 0 → p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E) ∧
      (∀ p ∈ basisBox x ×ˢ A, ‖φ p‖ ≤ 1) ∧
      ‖∑ i ∈ S, f i‖ ≤ ‖∑ p ∈ basisBox x ×ˢ A, φ p‖ := by
  let A := S.image Prod.snd
  let pack (p : R3 × R3) : CrtIndex := ((p.1,0),p.2)
  let φ (p : R3 × R3) := if pack p ∈ S then f (pack p) else 0
  have hzero : basisBox 0 = {0} := by
    ext a
    rw [basisBox_mem, mem_singleton]
    by_cases ha : a = 0
    · simp [ha]
    simp [ha]
  refine ⟨A,φ,?_,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hY
    exact (hs i hi).2
  · intro p _ hp
    have hi : pack p ∈ S := by
      by_contra hu
      exact hp (ite_eq_right hu)
    have hf : f (pack p) ≠ 0 := by simpa only [φ,ite_eq_left hi] using hp
    have hv : p.1^3*E ≠ 0 ∧ p.2 ∣ p.1^3*E := by
      simpa [pack,basisValue] using hd (pack p) hi hf
    exact ⟨fun h => hv.1 (by simp [h]),hv.2⟩
  · intro p _
    by_cases hi : pack p ∈ S
    · simpa only [φ,ite_eq_left hi] using hn (pack p) hi
    · simp [φ,hi]
  · have he : (∑ p ∈ basisBox x ×ˢ A, φ p) = ∑ i ∈ S, f i := by
      unfold φ
      rw [← sum_filter]
      refine sum_bij (fun p _ => pack p) (fun _ hp => (mem_filter.mp hp).2)
        ?_ ?_ (fun _ _ => rfl)
      · intro p _ q _ h
        exact Prod.ext (congrArg (fun i : CrtIndex => i.1.1) h)
          (congrArg (fun i : CrtIndex => i.2) h)
      · intro i hi
        obtain ⟨hx,hz⟩ := mem_product.mp (hs i hi).1
        rw [hzero,mem_singleton] at hz
        have heq : pack (i.1.1,i.2) = i := Prod.ext (Prod.ext rfl hz.symm) rfl
        refine ⟨(i.1.1,i.2),mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image_of_mem _ hi⟩,?_⟩,heq⟩
        rwa [heq]
    exact le_of_eq (congrArg norm he.symm)

end Chowla02

/- PoolData -/
namespace Chowla02
open Finset Polynomial Window
open scoped Classical

/-- One axis. The original witness sets form a rectangle. The two
inverses are chosen before the coefficients or the bases are selected. -/
structure PoolData (n d e r k : ℕ) where
  H : Window n d e r
  he : e ≤ d
  hr : 100 ≤ r
  hs : 200*n ≤ r*r
  hk : k = r/1000
  M : R3
  L : R3
  p : R3
  q : R3
  a : R3
  b : R3
  χ : AddChar (V3 (n-d-e)) ℂ
  hm : M ≠ 0
  hm' : M.natDegree = e
  ha : a.natDegree ≤ n-d-e+M.natDegree
  hp : p.Monic
  hp' : p.natDegree = r
  hq : q.Monic
  hq' : q.natDegree ≤ 6*k
  S : Finset R3
  J : Finset R3
  fac : R3 → Finset R3
  hZ : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z)
  hY : ∀ Y ∈ J, Y.Monic ∧ Y.natDegree = wideV d e r ∧ Y = ∏ P ∈ fac Y,P
  prime : ∀ Y ∈ J, ∀ P ∈ fac Y, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree
  hZY : ∀ Z ∈ S, ∀ Y ∈ J, IsCoprime Z Y
  hyu : ∀ Y ∈ J, IsCoprime Y (p*(M*q^3)) ∧ IsCoprime Y (W (M*L*p) (M*b-L*a))
  hc : ∀ Z ∈ S, ∀ Y ∈ J, IsCoprime (M*q^3) ((Z*Y)^2*(p*Y))
  I : R3 → R3 → R3
  A : R3 → R3 → R3
  inv : ∀ Z ∈ S, ∀ Y ∈ J, Y ∣ I Z Y*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1
  aux : ∀ Z ∈ S, ∀ Y ∈ J, (Z*Y)^2 ∣ M*q^3*A Z Y - (M*X^(n-d-e)+a)

namespace PoolData

variable {n d e r k : ℕ} (F : PoolData n d e r k)

noncomputable def raw (Z Y B : R3) : ℂ :=
  resPhase Z Y F.M F.L F.a F.b F.p (F.I Z Y) (F.A Z Y) B

noncomputable def layer (Z U : R3) : ℂ :=
  ∑ Y ∈ F.J, ∑ B ∈ resBox Z Y F.p F.q (resLength r (m n d e r) k) F.χ,
    if poolDiv (F.fac Y) (F.p*Y*B) = U then F.raw Z Y B else 0

noncomputable def total : ℂ :=
  ∑ Z ∈ F.S, ∑ Y ∈ F.J, ∑ B ∈ resBox Z Y F.p F.q (resLength r (m n d e r) k) F.χ,
    F.raw Z Y B

theorem total_layers :
    F.total = ∑ Z ∈ F.S, ∑ U ∈ (basisBox (wideV d e r+1)).filter Monic, F.layer Z U := by
  refine sum_congr rfl fun Z _ => ?_
  unfold layer
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun Y hy => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  have hp (P : R3) (hP : P ∈ F.fac Y) : P.Monic ∧ Irreducible P :=
    ⟨(F.prime Y hy P hP).1,(F.prime Y hy P hP).2.1⟩
  obtain ⟨hm,hd,he⟩ := F.hY Y hy
  have hdiv := poolDiv_dvd hp he (F.p*Y*B)
  have hdeg := natDegree_le_of_dvd hdiv hm.ne_zero
  have hmem : poolDiv (F.fac Y) (F.p*Y*B) ∈ (basisBox (wideV d e r+1)).filter Monic :=
    mem_filter.mpr ⟨(basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (hdeg.trans_lt (hd.trans_lt (Nat.lt_succ_self _))))),
      poolDiv_monic hp _⟩
  simp [hmem]

end PoolData
end Chowla02

/- PoolLayer -/
namespace Chowla02
open Polynomial Finset Window
open scoped Classical

/-- A degree-u slice has at most 3^u monic polynomials. Its cardinality
cancels the degree saving in the bound at each individual polynomial. -/
theorem poolLayer_degree {A V r : ℕ} (G : R3 → ℂ)
    (hg : ∀ U : R3, U.Monic → U.natDegree ≤ V →
      ‖G U‖ * 3^(2*r) ≤ (3:ℝ)^(A+(V-U.natDegree))) :
    ‖∑ U ∈ (basisBox (V+1)).filter Monic, G U‖ * 3^(2*r) ≤
      ((V+1:ℕ):ℝ) * 3^(A+V) := by
  let T := (basisBox (V+1)).filter Monic
  have ht (U : R3) (hu : U ∈ T) : U.natDegree ∈ range (V+1) := by
    obtain ⟨hb,hm⟩ := mem_filter.mp hu
    exact mem_range.mpr ((natDegree_lt_iff_degree_lt hm.ne_zero).mpr
      ((basisBox_mem _ _).mp hb))
  have hu (u : ℕ) (he : u ∈ range (V+1)) :
      ‖∑ U ∈ T.filter (fun U => U.natDegree = u), G U‖ * 3^(2*r) ≤ (3:ℝ)^(A+V) := by
    have hle : u ≤ V := Nat.le_of_lt_succ (mem_range.mp he)
    let D := T.filter fun U => U.natDegree = u
    have hc : D.card ≤ 3^u := by
      refine (card_le_card ?_).trans_eq (countMonicBox_card u)
      intro U hU
      obtain ⟨h,hd⟩ := mem_filter.mp hU
      exact (countMonicBox_mem _ _).mpr ⟨(mem_filter.mp h).2,hd⟩
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_card_nsmul D _ ((3:ℝ)^(A+(V-u))) ?_).trans ?_
    · intro U hU
      obtain ⟨h,hd⟩ := mem_filter.mp hU
      exact (hg U (mem_filter.mp h).2 (hd.trans_le hle)).trans_eq (by rw [hd])
    · rw [nsmul_eq_mul]
      have hcr : (D.card:ℝ) ≤ 3^u := by exact_mod_cast hc
      refine (mul_le_mul_of_nonneg_right hcr (by positivity)).trans_eq ?_
      rw [← pow_add, show u+(A+(V-u)) = A+V by omega]
  rw [← sum_fiberwise_of_maps_to ht G]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hu).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

theorem poolLayer_cost {n d e r : ℕ} (H : Window n d e r) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) : (wideA n d e r+2)*(wideV d e r+1) ≤ 3^r := by
  have hw : wideA n d e r + wideV d e r ≤ n := by
    rw [H.wide_total.1,H.witness.2.2.1]
    have hb := H.budget
    unfold Window.s Window.m Window.Δ
    omega
  have hn : n+2 ≤ r/2*(r/2) := by
    have hh : r ≤ 3*(r/2) := by omega
    nlinarith [Nat.mul_le_mul hh hh]
  have hu := hn.trans (var_square_le_three_pow (by omega))
  refine (Nat.mul_le_mul ((show wideA n d e r+2 ≤ n+2 by omega).trans hu)
    ((show wideV d e r+1 ≤ n+2 by omega).trans hu)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- First partition the witnesses by their height, then sum the monic
parameters by degree. The two layer counts together cost at most 3^r. -/
theorem poolLayer {n d e r : ℕ} (H : Window n d e r) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (S : Finset R3) (height : R3 → ℕ) (f : R3 → R3 → ℂ)
    (hh : ∀ Z ∈ S, height Z ≤ wideA n d e r+1)
    (hf : ∀ l ≤ wideA n d e r+1, ∀ U : R3, U.Monic → U.natDegree ≤ wideV d e r →
      ‖∑ Z ∈ S.filter (fun Z => height Z = l), f Z U‖ * 3^(2*r) ≤
        (3:ℝ)^(wideA n d e r+(wideV d e r-U.natDegree))) :
    ‖∑ Z ∈ S, ∑ U ∈ (basisBox (wideV d e r+1)).filter Monic, f Z U‖ * 3^r ≤
      (3:ℝ)^(wideA n d e r+wideV d e r) := by
  let A := wideA n d e r
  let V := wideV d e r
  let F (Z : R3) := ∑ U ∈ (basisBox (V+1)).filter Monic, f Z U
  have hm : ∀ Z ∈ S, height Z ∈ range (A+2) :=
    fun Z hz => mem_range.mpr (Nat.lt_succ_of_le (hh Z hz))
  have he (l : ℕ) (hl : l ∈ range (A+2)) :
      ‖∑ Z ∈ S.filter (fun Z => height Z = l), F Z‖ * 3^(2*r) ≤
        ((V+1:ℕ):ℝ) * 3^(A+V) := by
    unfold F
    rw [sum_comm]
    exact poolLayer_degree _ (hf l (Nat.le_of_lt_succ (mem_range.mp hl)))
  change ‖∑ Z ∈ S, F Z‖ * 3^r ≤ (3:ℝ)^(A+V)
  rw [← sum_fiberwise_of_maps_to hm F]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^r)
  rw [mul_assoc, ← pow_add, ← two_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum he).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_comm ((3:ℝ)^(A+V))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast poolLayer_cost H hr hs

end Chowla02

/- PoolFinish -/
namespace Chowla02
open Polynomial Finset Window
open scoped Classical

/-- Choose one reduced basis for each first witness. Fixing the smaller
degree then fixes the larger one as well. -/
theorem poolFinish_height {n d e r k : ℕ} (F : PoolData n d e r k) :
    ∃ height : R3 → ℕ, ∀ Z ∈ F.S,
      height Z ≤ wideA n d e r+1 ∧
      height Z ≤ wideA n d e r+1-height Z ∧
      height Z % 3 ≠ (wideA n d e r+1-height Z) % 3 ∧
      ∃ E K : R3, W E K = Z ∧ E.natDegree = height Z ∧
        K.natDegree = wideA n d e r+1-height Z := by
  have h (Z : R3) : ∃ l : ℕ, Z ∈ F.S →
      l ≤ wideA n d e r+1 ∧ l ≤ wideA n d e r+1-l ∧
      l % 3 ≠ (wideA n d e r+1-l) % 3 ∧
      ∃ E K : R3, W E K = Z ∧ E.natDegree = l ∧ K.natDegree = wideA n d e r+1-l := by
    by_cases hz : Z ∈ F.S
    · obtain ⟨hm,ha,hc⟩ := F.hZ Z hz
      obtain ⟨E,K,hw,hle,hmod⟩ := basisReduce hm.ne_zero (squarefree_W_exists Z hc)
      have hE : E ≠ 0 := by
        intro he
        apply hm.ne_zero
        rw [← hw,he]
        simp [W]
      have hK : K ≠ 0 := by
        intro he
        apply hm.ne_zero
        rw [← hw,he]
        simp [W]
      have ht := W_natDegree_add_one hE hK hmod
      rw [hw,ha] at ht
      have hk : K.natDegree = wideA n d e r+1-E.natDegree := by omega
      refine ⟨E.natDegree,fun _ => ⟨by omega,hle.trans_eq hk,?_,E,K,hw,rfl,hk⟩⟩
      rwa [← hk]
    exact ⟨0,fun he => (hz he).elim⟩
  exact ⟨fun Z => Classical.choose (h Z), fun Z => Classical.choose_spec (h Z)⟩

theorem poolFinish (G : ∀ {n d e r k : ℕ} (F : PoolData n d e r k),
    ∀ {l w : ℕ} {U : R3} {S : Finset R3}, S ⊆ F.S → l+w = wideA n d e r+1 →
      l ≤ w → l % 3 ≠ w % 3 → U.Monic → U.natDegree ≤ wideV d e r →
      (∀ Z ∈ S, Z ≠ 0 ∧ ∃ E K : R3, W E K = Z ∧ E.natDegree = l ∧ K.natDegree = w) →
      ‖∑ Z ∈ S, F.layer Z U‖ * 3^(2*r) ≤ (3:ℝ)^(wideA n d e r+(wideV d e r-U.natDegree)))
    {n d e r k : ℕ} (F : PoolData n d e r k) :
    ‖F.total‖ * 3^r ≤ (3:ℝ)^poolDegree n d e r := by
  obtain ⟨height,hh⟩ := poolFinish_height F
  rw [F.total_layers,poolDegree]
  refine poolLayer F.H F.hr F.hs F.S height F.layer (fun Z hz => (hh Z hz).1) ?_
  intro l hl U hm hd
  rcases (F.S.filter fun Z => height Z = l).eq_empty_or_nonempty with hT | ⟨Z,hZ⟩
  · rw [hT,sum_empty,norm_zero,zero_mul]
    positivity
  obtain ⟨hz,he⟩ := mem_filter.mp hZ
  have ht := hh Z hz
  rw [he] at ht
  refine G F (l := l) (w := wideA n d e r+1-l) (filter_subset _ _)
    (Nat.add_sub_of_le hl) ht.2.1 ht.2.2.1 hm hd ?_
  intro Y hy
  obtain ⟨hY,hyl⟩ := mem_filter.mp hy
  have h := (hh Y hY).2.2.2
  rw [hyl] at h
  exact ⟨(F.hZ Y hY).1.ne_zero,h⟩

end Chowla02

/- PoolIndex -/
namespace Chowla02
open Finset Polynomial Window
open scoped Classical

noncomputable def poolScale (U : R3) (i : CrtIndex) : R3 × R3 :=
  (U*i.1.1,U*i.1.2)

namespace PoolData

variable {n d e r k l w : ℕ} (F : PoolData n d e r k) (U : R3)

def Allowed (i : CrtIndex) (T : Finset R3) : Prop :=
  U*i.2 ∈ F.J ∧ T ⊆ F.fac (U*i.2) ∧ i.2 = ∏ P ∈ T,P ∧
    PoolTrim (U*i.2) (poolScale U i) U T i.1

noncomputable def rows (l w : ℕ) : Finset CrtIndex :=
  (((basisBox (coeffLen n d e r k l U.natDegree)) ×ˢ
      (basisBox (coeffLen n d e r k w U.natDegree))) ×ˢ
      basisBox (wideV d e r+1)).filter fun i => ∃ T, F.Allowed U i T

noncomputable def localSet (i : CrtIndex) : Finset R3 :=
  if h : ∃ T, F.Allowed U i T then h.choose else ∅

noncomputable def phaseBase : CrtBase :=
  crtPhaseBase (F.q^3*F.p^2*F.L^2*F.M^2) (W (F.M*F.L*F.p) (F.M*F.b-F.L*F.a))

noncomputable def term (i : CrtIndex) (E K : R3) : ℂ :=
  let Z := W E K
  let Y := U*i.2
  if poolScale U i ∈ basisSet Z Y F.p F.q E K (resLength r (m n d e r) k) F.χ
    then basisPhase Z Y F.M F.L F.a F.b F.p (F.I Z Y) (F.A Z Y) E K (poolScale U i)
    else 0

def Active (S : Finset R3) (l w : ℕ) (E K : R3) : Prop :=
  W E K ∈ S ∧ E.natDegree = l ∧ K.natDegree = w

variable {F U} {i : CrtIndex} {E K : R3}

theorem row_spec (hi : i ∈ F.rows U l w) :
    i.1 ∈ basisBox (coeffLen n d e r k l U.natDegree) ×ˢ
      basisBox (coeffLen n d e r k w U.natDegree) ∧
    F.Allowed U i (F.localSet U i) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  refine ⟨(mem_product.mp h).1,?_⟩
  rw [localSet, dite_eq_left h']
  exact h'.choose_spec

theorem term_mem (ht : F.term U i E K ≠ 0) :
    poolScale U i ∈ basisSet (W E K) (U*i.2) F.p F.q E K
      (resLength r (m n d e r) k) F.χ := by
  by_contra hn
  exact ht (ite_eq_right hn)

theorem term_norm (F : PoolData n d e r k) (U : R3) (i : CrtIndex) (E K : R3) :
    ‖F.term U i E K‖ ≤ 1 := by
  simp only [term]
  split
  · exact (AddChar.norm_apply _ _).le
  simp

end PoolData
end Chowla02

/- PoolValid -/
namespace Chowla02
open Polynomial Finset Window
open scoped Classical

namespace PoolData

variable {n d e r k l w : ℕ} {F : PoolData n d e r k} {U : R3} {i : CrtIndex}

/-- The local phase is nonzero on every retained prime. A single first
witness supplies the inverse identity, independently of the row value. -/
theorem row_valid (hs : F.S.Nonempty) (hi : i ∈ F.rows U l w) :
    CrtValid r (wideV d e r - U.natDegree)
      (coeffLen n d e r k l U.natDegree) (coeffLen n d e r k w U.natDegree)
      F.phaseBase (poolMod F.p F.M F.q) i (F.localSet U i) := by
  obtain ⟨ht,hy,hsub,he,htrim⟩ := row_spec hi
  have hp (P : R3) (hP : P ∈ F.localSet U i) := F.prime _ hy P (hsub hP)
  have hd (P : R3) (hP : P ∈ F.localSet U i) : P ∣ U*i.2 :=
    (htrim.mem_iff.mp hP).2.2.1
  refine ⟨ht,he,?_,hp,?_,?_,htrim.primitive⟩
  · have hm : (∏ P ∈ F.localSet U i,P).Monic :=
      monic_prod_of_monic _ _ fun P hP => (hp P hP).1
    have hv := (F.hY _ hy).2.1
    rw [htrim.factor,natDegree_mul htrim.monic.ne_zero hm.ne_zero] at hv
    omega
  · intro P hP
    exact ((F.hyu _ hy).1.of_isCoprime_of_dvd_left (hd P hP)).pow_right
  · obtain ⟨Z,hZ⟩ := hs
    obtain ⟨E,K,hW⟩ := squarefree_W_exists Z (F.hZ Z hZ).2.2
    have hI : U*(∏ P ∈ F.localSet U i,P) ∣ F.I Z (U*i.2) *
        (F.q^3*F.p^2*F.L^2*F.M^2*(derivative (U*(∏ P ∈ F.localSet U i,P)))^2*
          (W E K)^2)-1 := by
      rw [← htrim.factor,hW]
      convert F.inv Z hZ _ hy using 1
      ring
    have hv : (∏ P ∈ F.localSet U i,P) ∣ basisValue E K (0,0) := by simp [basisValue]
    intro P hP
    exact (crtPhase_prod htrim.primes hI hv (W (F.M*F.L*F.p) (F.M*F.b-F.L*F.a))).2 P hP
      ((hp P hP).2.1.coprime_iff_not_dvd.mp
        ((F.hyu _ hy).2.of_isCoprime_of_dvd_left (hd P hP)))

/-- Removing the common factor preserves nonvanishing and leaves the
residual modulus dividing the unscaled basis value. -/
theorem row_support {E K : R3} (hi : i ∈ F.rows U l w) (ht : F.term U i E K ≠ 0) :
    basisValue E K i.1 ≠ 0 ∧ i.2 ∣ basisValue E K i.1 := by
  obtain ⟨_,_,he,htrim⟩ := (row_spec hi).2
  have hm := term_mem ht
  simp only [basisSet,mem_filter] at hm
  obtain ⟨_,hn,hv,_⟩ := hm
  constructor
  · intro hz
    exact hn (by rw [poolScale,basisValue_scale,hz,mul_zero])
  · rw [he]
    exact (crtTrim_dvd htrim.factor htrim.cop E K i.1).mp
      ((dvd_mul_left (U*i.2) F.p).trans hv)

end PoolData
end Chowla02

/- PoolLink -/
namespace Chowla02
open Finset Polynomial Window
open scoped Classical

namespace PoolData

/-- The cubic coefficient pair cannot become zero in another nonsingular
basis if its original value was nonzero. -/
private theorem row_value_ne {E K E' K' : R3} {t : R3 × R3}
    (hz : (W E' K').Monic) (hv : basisValue E K t ≠ 0) :
    basisValue E' K' t ≠ 0 := by
  intro he
  have ht : t = (0,0) := by
    apply basis_unique hz.ne_zero (show W E' K' = W E' K' from rfl)
    change basisValue E' K' t = basisValue E' K' (0,0)
    rw [he]
    simp [basisValue]
  exact hv (by rw [ht]; simp [basisValue])

/-- On a fixed pair of column fibers the front phase is constant. The
remaining product of local phases carries the divisibility condition at Y. -/
theorem row_link {n d e r k l w : ℕ} {F : PoolData n d e r k}
    {U : R3} {S : Finset R3} {i : CrtIndex} (hs : S ⊆ F.S)
    (hw : l+w = wideA n d e r+1) (hd : l % 3 ≠ w % 3) (hi : i ∈ F.rows U l w) :
    PoolLink l w (boundDelta n d e r k) (poolMod F.p F.M F.q) F.phaseBase i
      (F.localSet U i) (Active S l w) (F.term U i) := by
  let Y := U*i.2
  let t := poolScale U i
  obtain ⟨hy,_,_,htrim⟩ := (row_spec hi).2
  obtain ⟨hY,hdy,_⟩ := F.hY Y hy
  rintro E K ⟨hZ,hE,hK⟩ hterm
  have hzs := hs hZ
  obtain ⟨hz,hdz,_⟩ := F.hZ _ hzs
  have hmem : t ∈ basisSet (W E K) Y F.p F.q E K
      (resLength r (m n d e r) k) F.χ := term_mem hterm
  simp only [basisSet,mem_filter] at hmem
  obtain ⟨ht,hne,hdiv,htest⟩ := hmem
  rw [basisLength,natDegree_mul F.hp.ne_zero hY.ne_zero,
    natDegree_mul hz.ne_zero hY.ne_zero,F.hp',hdy,hdz] at ht
  refine ⟨crtFront (W E K) Y F.p (F.A (W E K) Y) (basisValue E K t),
    (crtFront_norm _ _ _ _ _).le,?_⟩
  rintro E' he' K' hk' ⟨hZ',hE',hK'⟩
  have hzs' := hs hZ'
  obtain ⟨hz',hdz',_⟩ := F.hZ _ hzs'
  obtain ⟨hb,hp⟩ := poolColumns (t := t) F.H F.hr F.hk F.hq F.hq' hY hdy F.hp F.hp'
    hz hz' hdz hdz' hE hK hE' hK' hw he' hk' ht F.hm
  by_cases hv : Y ∣ basisValue E' K' t
  · have hp' : F.p ∣ basisValue E' K' t := hp.mp ((dvd_mul_right _ _).trans hdiv)
    have hdiv' : F.p*Y ∣ basisValue E' K' t :=
      (F.hyu Y hy).1.of_mul_right_left.symm.mul_dvd hp' hv
    obtain ⟨hfront,htest'⟩ := poolBoundary (hz.mul hY) (hz'.mul hY) F.hm F.hq
      (F.hp.mul hY) (F.hp.mul hY) (F.hc _ hzs Y hy) (F.hc _ hzs' Y hy)
      (F.aux _ hzs Y hy) (F.aux _ hzs' Y hy) hdiv hdiv' F.ha hb F.χ
    have hne' := row_value_ne hz' hne
    have hmem' : t ∈ basisSet (W E' K') Y F.p F.q E' K'
        (resLength r (m n d e r) k) F.χ := by
      refine mem_filter.mpr ⟨?_,hne',hdiv',htest'.mp htest⟩
      have hmod : E'.natDegree % 3 ≠ K'.natDegree % 3 := by rwa [hE',hK']
      apply (basisParams_mem hz'.ne_zero (show W E' K' = W E' K' from rfl) hmod _ _).mpr
      apply (natDegree_lt_iff_degree_lt hne').mp
      have hheight := hb.hv'
      rw [basisLength,natDegree_mul hz'.ne_zero hY.ne_zero,hdz',hdy]
      omega
    have hval : F.term U i E' K' = basisPhase (W E' K') Y F.M F.L F.a F.b F.p
        (F.I (W E' K') Y) (F.A (W E' K') Y) E' K' t := ite_eq_left hmem'
    have hf : crtFront (W E K) Y F.p (F.A (W E K) Y) (basisValue E K t) =
        crtFront (W E' K') Y F.p (F.A (W E' K') Y) (basisValue E' K' t) := by
      unfold crtFront
      rw [hfront]
    rw [hval,hf]
    exact crtPhase_split (t := i.1) htrim.primes htrim.monic htrim.factor htrim.cop
      (F.inv _ hzs' Y hy) hv F.a F.b (F.A (W E' K') Y)
  · have hzero : F.term U i E' K' = 0 := by
      by_contra hn
      have hx := term_mem hn
      simp only [basisSet,mem_filter] at hx
      exact hv ((dvd_mul_left Y F.p).trans hx.2.2.1)
    have hoff : ¬(∏ P ∈ F.localSet U i,P) ∣ basisValue E' K' i.1 :=
      fun h => hv ((crtTrim_dvd htrim.factor htrim.cop E' K' i.1).mpr h)
    rw [hzero,crtPhase_zero htrim.primes hoff F.phaseBase,mul_zero]

end PoolData
end Chowla02

/- PoolReindex -/
namespace Chowla02.PoolData
open Finset Polynomial Window
open scoped Classical

variable {n d e r k l w : ℕ} {F : PoolData n d e r k} {U E K Y : R3}

theorem layer_basis (hz : W E K ∈ F.S) (hd : E.natDegree % 3 ≠ K.natDegree % 3) (U : R3) :
    F.layer (W E K) U =
      ∑ Y ∈ F.J, ∑ t ∈ (basisSet (W E K) Y F.p F.q E K
        (resLength r (m n d e r) k) F.χ).filter
          (fun t => poolDiv (F.fac Y) (basisValue E K t) = U),
        basisPhase (W E K) Y F.M F.L F.a F.b F.p (F.I (W E K) Y) (F.A (W E K) Y) E K t := by
  obtain ⟨hm,_,hc⟩ := F.hZ _ hz
  refine sum_congr rfl fun Y hy => ?_
  have hy' := (F.hY _ hy).1
  rw [sum_resBox_basis hm.ne_zero hc (show W E K = W E K from rfl) hd F.hp hy',sum_filter]
  refine sum_congr rfl fun t ht => ?_
  have hv : F.p*Y ∣ basisValue E K t := (mem_filter.mp ht).2.2.1
  have he : F.p*Y*(basisValue E K t /ₘ (F.p*Y)) = basisValue E K t := by
    obtain ⟨B,hB⟩ := hv
    rw [hB,mul_divByMonic_cancel_left B (F.hp.mul hy')]
  rw [he,raw,basisPhase_eq F.hp hy' _ _ _ _ _ _ _ _ _ _ hv]

theorem row_intro {t : R3 × R3} (hz : W E K ∈ F.S) (hy : Y ∈ F.J)
    (hE : E.natDegree = l) (hK : K.natDegree = w)
    (ht : t ∈ basisSet (W E K) Y F.p F.q E K (resLength r (m n d e r) k) F.χ)
    (hu : poolDiv (F.fac Y) (basisValue E K t) = U) :
    ∃ i ∈ F.rows U l w, U*i.2 = Y ∧ poolScale U i = t := by
  obtain ⟨hm,hd,hf⟩ := F.hY Y hy
  obtain ⟨hz',hdz,_⟩ := F.hZ _ hz
  obtain ⟨T,c,hs,hc⟩ := poolIntrinsic
    (fun P hp => ⟨(F.prime Y hy P hp).1,(F.prime Y hy P hp).2.1⟩)
    hf (F.hZY _ hz Y hy) t
  rw [hu] at hc
  let D := ∏ P ∈ T,P
  let i : CrtIndex := (c,D)
  have hy' : U*i.2 = Y := hc.factor.symm
  have ht' : poolScale U i = t := hc.scale.symm
  refine ⟨i,mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,T,?_⟩,hy',ht'⟩
  · have h := (mem_filter.mp ht).1
    have hl : basisLength (W E K) Y F.p (resLength r (m n d e r) k) = wideLen n d e r k := by
      rw [basisLength,natDegree_mul F.hp.ne_zero hm.ne_zero,natDegree_mul hz'.ne_zero hm.ne_zero,
        F.hp',hdz,hd,wideLen]
    rw [hl,basisParams,hE,hK,hc.scale,mem_product,countTrim_mem hc.monic.ne_zero,
      countTrim_mem hc.monic.ne_zero] at h
    exact mem_product.mpr h
  · have hdiv : i.2 ∣ Y := ⟨U, by rw [← hy',mul_comm]⟩
    have hd' := natDegree_le_of_dvd hdiv hm.ne_zero
    exact (basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (hd'.trans_lt (hd.trans_lt (Nat.lt_succ_self _)))))
  · rw [Allowed,hy',ht']
    exact ⟨hy,hs,rfl,hc⟩

theorem row_div {i : CrtIndex} (hz : W E K ∈ F.S) (hi : i ∈ F.rows U l w) :
    poolDiv (F.fac (U*i.2)) (basisValue E K (poolScale U i)) = U := by
  obtain ⟨hy,_,_,hc⟩ := (row_spec hi).2
  obtain ⟨T,c,_,hc'⟩ := poolIntrinsic
    (fun P hp => ⟨(F.prime _ hy P hp).1,(F.prime _ hy P hp).2.1⟩)
    (F.hY _ hy).2.2 (F.hZY _ hz _ hy) (poolScale U i)
  exact (poolTrim_unique hc' hc).1

theorem layer_rows (hz : W E K ∈ F.S) (hE : E.natDegree = l) (hK : K.natDegree = w)
    (hd : l % 3 ≠ w % 3) (hU : U.Monic) :
    F.layer (W E K) U = ∑ i ∈ F.rows U l w, F.term U i E K := by
  have hd' : E.natDegree % 3 ≠ K.natDegree % 3 := by rwa [hE,hK]
  let B (Y : R3) := basisSet (W E K) Y F.p F.q E K (resLength r (m n d e r) k) F.χ
  let D (i : CrtIndex) := poolScale U i ∈ B (U*i.2)
  have he :
      (∑ i ∈ F.rows U l w, F.term U i E K) =
      ∑ i ∈ (F.rows U l w).filter D, basisPhase (W E K) (U*i.2) F.M F.L F.a F.b F.p
        (F.I (W E K) (U*i.2)) (F.A (W E K) (U*i.2)) E K (poolScale U i) := by
    rw [sum_filter]
    rfl
  rw [layer_basis hz hd',sum_sigma' (σ := fun _ : R3 => R3 × R3),he]
  symm
  refine sum_bij (fun i _ => ⟨U*i.2,poolScale U i⟩) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h,hd⟩ := mem_filter.mp hi
    exact mem_sigma.mpr ⟨(row_spec h).2.1,mem_filter.mpr ⟨hd,row_div hz h⟩⟩
  · intro i _ i' _ heq
    have hY : U*i.2 = U*i'.2 := congrArg Sigma.fst heq
    have hT : poolScale U i = poolScale U i' :=
      congrArg (fun t : Σ _ : R3, R3 × R3 => t.2) heq
    exact Prod.ext (Prod.ext (mul_left_cancel₀ hU.ne_zero (congrArg Prod.fst hT))
      (mul_left_cancel₀ hU.ne_zero (congrArg Prod.snd hT))) (mul_left_cancel₀ hU.ne_zero hY)
  · rintro ⟨Y,t⟩ hh
    obtain ⟨hy,ht⟩ := mem_sigma.mp hh
    obtain ⟨ht',hu⟩ := mem_filter.mp ht
    obtain ⟨i,hi,hy',ht''⟩ := row_intro hz hy hE hK ht' hu
    change U*i.2 = Y at hy'
    change poolScale U i = t at ht''
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,?_⟩
    · unfold D
      rw [hy',ht'']
      exact ht'
    rw [hy',ht'']
  · exact fun _ _ => rfl

end Chowla02.PoolData

/- PoolEnter -/
namespace Chowla02
open Finset Polynomial Window
open scoped Classical

private theorem poolEnter_rect {n d e r : ℕ} {S J : Finset R3} {M L a b h p q Z₀ : R3}
    (G : ∀ {k : ℕ} (F : PoolData n d e r k), ‖F.total‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r)
    (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r) (hs : 200*n ≤ r*r)
    (hm : M.natDegree = e) (hM : M ≠ 0) (ha : a.natDegree ≤ n-d-e+M.natDegree)
    (hab : M*b-L*a=h) (hp : p.Monic) (hi : Irreducible p) (hpr : p.natDegree = r)
    (hph : ¬p ∣ M*L*h) (hq : q.Monic) (hd : q.natDegree ≤ 6*(r/1000))
    (χ : AddChar (V3 (n-d-e)) ℂ)
    (hχ : ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (m n d e r) (r/1000) ∧
      x.val = q^3*v) → χ x = 1) (h₀ : Z₀ ∈ S)
    (hZ : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z))
    (hY : ∀ Y ∈ J, Y.Monic ∧ Y.natDegree = wideV d e r)
    (hpair : ∀ Z ∈ S, ∀ Y ∈ J, IsCoprime (Z*Y) (derivative (Z*Y)) ∧
      IsCoprime (Z*Y) (M*L) ∧ IsCoprime (Z*Y) (p*q) ∧
      IsCoprime (Z*Y) (W (M*L*p) h) ∧ IsCoprime Z Y)
    (hfac : ∀ Y ∈ J, ∃ V : Finset R3, Y = (∏ P ∈ V,P) ∧
      ∀ P ∈ V, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree) :
    ‖∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r := by
  choose! fac hprod hprime using hfac
  have hyu (Y : R3) (hy : Y ∈ J) :
      IsCoprime Y (p*(M*q^3)) ∧ IsCoprime Y (W (M*L*p) (M*b-L*a)) := by
    obtain ⟨_,hml,hpq,hw,_⟩ := hpair Z₀ h₀ Y hy
    have hx := hpq.of_mul_left_right
    rw [hab]
    exact ⟨hx.of_mul_right_left.mul_right (hml.of_mul_left_right.of_mul_right_left.mul_right
      hx.of_mul_right_right.pow_right), hw.of_mul_left_right⟩
  have hpm : ¬p ∣ M := fun ht => hph ((ht.mul_right L).mul_right h)
  have hpq : ¬p ∣ q := by
    intro ht
    have := natDegree_le_of_dvd ht hq.ne_zero
    omega
  have hc (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :
      IsCoprime (M*q^3) ((Z*Y)^2*(p*Y)) := by
    obtain ⟨_,hml,hpq',_⟩ := hpair Z hz Y hy
    exact poolUnit hi hpm hpq (hml.of_mul_right_left.mul_right hpq'.of_mul_right_right)
  obtain ⟨_,hj,hpj⟩ := resLength_window H hr rfl hd
  have hrep (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :=
    dualRemainder_short (hZ Z hz).1 (hY Y hy).1 (hpair Z hz Y hy).1
      (hpair Z hz Y hy).2.1.of_mul_right_left
      (hpair Z hz Y hy).2.1.of_mul_left_right.of_mul_right_right
      (hpair Z hz Y hy).2.2.1 a b χ (hpr.trans_le hpj) hj hχ
  choose! I A hinv haux hrem using hrep
  let F : PoolData n d e r (r/1000) :=
    { H := H, he := he, hr := hr, hs := hs, hk := rfl
      M := M, L := L, p := p, q := q, a := a, b := b, χ := χ
      hm := hM, hm' := hm, ha := ha, hp := hp, hp' := hpr, hq := hq, hq' := hd
      S := S, J := J, fac := fac, hZ := hZ
      hY := fun Y hy => ⟨(hY Y hy).1,(hY Y hy).2,hprod Y hy⟩
      prime := hprime, hZY := fun Z hz Y hy => (hpair Z hz Y hy).2.2.2.2
      hyu := hyu, hc := hc, I := I, A := A, inv := hinv, aux := haux }
  let R (Z Y : R3) := ∑ B ∈ resBox Z Y p q (resLength r (m n d e r) (r/1000)) χ, F.raw Z Y B
  have heq : (∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ) = F.total := by
    refine Eq.trans ?_ (poolPairs_sum (fun Z hz => (hZ Z hz).1) (fun Y hy => (hY Y hy).1) R)
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hz',hy'⟩ := poolPairs_mem.mp hz
    exact hrem z.1.val hz' z.2.val hy'
  rw [heq]
  exact G F

set_option maxHeartbeats 2000000 in
private theorem poolEnter_rows {n d e r : ℕ} {S J : Finset R3} {M L a b h p q : R3}
    (G : ∀ {k : ℕ} (F : PoolData n d e r k), ‖F.total‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r)
    (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r) (hs : 200*n ≤ r*r)
    (hm : M.natDegree = e) (hM : M ≠ 0) (ha : a.natDegree ≤ n-d-e+M.natDegree)
    (hab : M*b-L*a=h) (hp : p.Monic) (hi : Irreducible p) (hpr : p.natDegree = r)
    (hph : ¬p ∣ M*L*h) (hq : q.Monic) (hd : q.natDegree ≤ 6*(r/1000))
    (χ : AddChar (V3 (n-d-e)) ℂ)
    (hχ : ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < resLength r (m n d e r) (r/1000) ∧
      x.val = q^3*v) → χ x = 1)
    (hZ : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z))
    (hY : ∀ Y ∈ J, Y.Monic ∧ Y.natDegree = wideV d e r)
    (s : BandSplit r (wideA n d e r) (wideV d e r))
    (hu : poolPairs S J = poolRows s M L h p) :
    ‖∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r := by
  rcases S.eq_empty_or_nonempty with hS | ⟨Z₀,h₀⟩
  · have hz : poolPairs S J = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have hf := (poolPairs_mem.mp hz).1
      rw [hS] at hf
      exact notMem_empty _ hf
    rw [hz, sum_empty, norm_zero, zero_mul]
    positivity
  have hmem (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :
      (⟨Z,(hZ Z hz).1⟩,⟨Y,(hY Y hy).1⟩) ∈ poolRows s M L h p :=
    by
      rw [← hu]
      exact (poolPairs_mem (I := S) (J := J)).mpr ⟨hz,hy⟩
  have hpair (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ J) :
      IsCoprime (Z*Y) (derivative (Z*Y)) ∧ IsCoprime (Z*Y) (M*L) ∧
      IsCoprime (Z*Y) (p*q) ∧ IsCoprime (Z*Y) (W (M*L*p) h) ∧ IsCoprime Z Y :=
    poolBasis (z := (⟨Z,(hZ Z hz).1⟩,⟨Y,(hY Y hy).1⟩))
      (M := M) (L := L) (h := h) (p := p) (q := q) s hr hi hpr hq.ne_zero hd (hmem Z hz Y hy)
  have hfac (Y : R3) (hy : Y ∈ J) : ∃ V : Finset R3, Y = (∏ P ∈ V,P) ∧
      ∀ P ∈ V, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree :=
    poolBasisY (z := (⟨Z₀,(hZ Z₀ h₀).1⟩,⟨Y,(hY Y hy).1⟩))
      (M := M) (L := L) (h := h) (p := p) s (hmem Z₀ h₀ Y hy)
  exact poolEnter_rect (S := S) (J := J) (M := M) (L := L) (p := p) (q := q) G H he hr hs hm hM ha hab hp hi hpr hph hq hd χ hχ
    h₀ hZ hY hpair hfac

/-- Pass from the original axis sum to a rectangle with fixed inverse
functions. No choice of an inverse depends on a coefficient or a basis. -/
theorem poolEnter (G : ∀ {n d e r k : ℕ} (F : PoolData n d e r k),
    ‖F.total‖ * 3^r ≤ (3 : ℝ)^poolDegree n d e r) : PoolGoal := by
  intro n d e r H he hr hs M L a b h p q hm _ hM _ ha hab hp hi hpr hph hq hd χ hχ s
  let S := poolBand s.j₁ s.q₁ s.t₁ (poolExclude M L h p)
  let J := poolBand s.j₂ s.q₂ s.t₂ (poolExclude M L h p)
  change ‖∑ z ∈ poolPairs S J, dualRemainder p M L a b z χ‖ * 3^r ≤
    (3 : ℝ)^poolDegree n d e r
  obtain ⟨_,hlt,hgap,hsep,_⟩ := s.ordered
  have hZ (Z : R3) (hz : Z ∈ S) :
      Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z) := by
    obtain ⟨hz',hd',hs',_⟩ := poolBand_spec (H := poolExclude M L h p) (Z := Z) (t := s.t₁) (hlt.trans hgap) hz
    exact ⟨hz',hd'.trans s.left.symm, PerfectField.separable_iff_squarefree.mpr hs'⟩
  have hY (Y : R3) (hy : Y ∈ J) : Y.Monic ∧ Y.natDegree = wideV d e r := by
    obtain ⟨hy',hd',_⟩ := poolBand_spec (H := poolExclude M L h p) (Z := Y) (t := s.t₂) (hgap.trans hsep) hy
    exact ⟨hy',hd'.trans s.right.symm⟩
  exact poolEnter_rows (S := S) (J := J) (M := M) (L := L) (p := p) (q := q)
    (fun F => G F) H he hr hs hm hM ha hab hp hi hpr hph hq hd χ hχ hZ hY s rfl

end Chowla02

/- PoolClose -/
namespace Chowla02
open Finset Polynomial Window PoolData
open scoped Classical

theorem poolEstimate {n d e r k : ℕ} (F : PoolData n d e r k)
    {l w : ℕ} {U : R3} {S : Finset R3} (hs : S ⊆ F.S) (hw : l+w = wideA n d e r+1)
    (hl : l ≤ w) (hd : l % 3 ≠ w % 3) (hU : U.Monic) (hu : U.natDegree ≤ wideV d e r)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E K : R3, W E K = Z ∧ E.natDegree = l ∧ K.natDegree = w) :
    ‖∑ Z ∈ S, F.layer Z U‖ * 3^(2*r) ≤ (3:ℝ)^(wideA n d e r+(wideV d e r-U.natDegree)) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero,zero_mul]
    positivity
  have hv := fun i (hi : i ∈ F.rows U l w) => row_valid (h.mono hs) hi
  have hr (E K : R3) (ha : Active S l w E K) :=
    layer_rows (hs ha.1) ha.2.1 ha.2.2 hd hU
  rcases Nat.eq_zero_or_pos (coeffLen n d e r k w U.natDegree) with hy|hy
  · refine varSingle_witness F.H F.he F.hr F.hk F.hq' F.hs hw hl hu hy hS
      (fun Z => F.layer Z U) ?_
    rintro Z hz E K rfl hE hK
    rw [hr E K ⟨hz,hE,hK⟩]
    refine poolSingle (E := E) (K := K) (F.rows U l w) (fun i => F.term U i E K)
      ?_ (fun i _ => F.term_norm U i E K) (fun _ hi => row_support hi)
    intro i hi
    exact ⟨by rw [← hy]; exact (hv i hi).ht,_,(hv i hi).hY,(hv i hi).hp⟩
  obtain ⟨hn,hc⟩ := poolMod_cost F.hp F.hp' F.hm F.hm' F.hq n d k
  obtain ⟨G,hext,hrep⟩ := poolExtend hn F.phaseBase (F.rows U l w) (F.localSet U)
    (Active S l w) (F.term U) hv (fun _ hi => row_link hs hw hd hi)
  refine crtWitness F.H F.he F.hr F.hk F.hq' F.hs hw hl hu hy hS
    (fun Z => F.layer Z U) G ?_ hn hc (fun X Y => hrep _ _)
  rintro Z hz ⟨E,K⟩ rfl hE hK
  exact (hr E K ⟨hz,hE,hK⟩).trans (hext E K ⟨hz,hE,hK⟩).symm

theorem poolGoal : PoolGoal :=
  poolEnter (fun F => poolFinish (fun F => poolEstimate F) F)

theorem task02 : Task02 := task02_of_pool poolGoal

end Chowla02
