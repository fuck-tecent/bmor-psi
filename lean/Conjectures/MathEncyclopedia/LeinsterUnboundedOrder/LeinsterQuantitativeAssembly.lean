import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperExponents
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyEstimates
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterParameterLimits

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice LeinsterSplice Filter Topology

def paperUpperCoefficient : ℕ := 1000000000001

def HasPaperRealization (n : ℕ) : Prop :=
  ∃ l : paperFactors n → ℕ,
  ∃ Bmat : ∀ s, PaperGamma n → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2),
    l (Sum.inl ())≤paperB n ∧
    (∀ s : smalls n, l (Sum.inr s)≤ smallDegree n s) ∧
    (∀ s, Function.Injective (matrixCombination (Bmat s))) ∧
    ∀ a : CoefficientArray (paperJ n), (∀ η j, |a η j|≤2^(2000*n^3)) →
      HasPolynomialSums (2^(n^3)*familyFactorCard (paperDegree n) l) (n^3)
        (familyPolynomial (paperDegree n) l Bmat+
          deltaPolynomial (paperD n) (paperK n) (paperJ n) a)

theorem paper_center_power_ge (n : ℕ) (hn : 1000≤n) : n≤2^(n^6/4) := by
  have h5 : 4≤n^5 := by have := Nat.pow_le_pow_left (show 2≤n by omega) 5; norm_num at this; omega
  have ha : n≤n^6/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).2
    calc
      n*4≤n*n^5 := Nat.mul_le_mul_left n h5
      _ = n^6 := by ring
  exact (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) ha)

set_option maxHeartbeats 1200000 in
theorem paper_quantitative_box_at {N L₀ n c k : ℕ} {R₀ C ε : ℝ}
    (hn : 1000≤n) (hne : Even n) (hN : N≤n)
    (hL₀ : L₀≤(paperUpperCoefficient+8)*n^5)
    (hε : 0<ε) (hε1 : ε<1) (hR₀ : R₀≤2*(1-ε)/(1+ε))
    (hresidue : Real.exp (((2003*n:ℕ):ℝ)*256/(2:ℝ)^(n^4))+1/(2:ℝ)^n < 1+ε)
    (hC : 0<C) (hc : C≤(2:ℝ)^c)
    (hsize : 7*n^5+2*(c+(paperUpperCoefficient+8)*n^5*k)≤n^6/4)
    (hbase : HasPaperRealization n) : Nonempty (BoxPackage N L₀ R₀ C k) := by
  classical
  obtain ⟨l,Bmat,hlmain,hlsmall,hBmat,hreal⟩ := hbase
  let d := paperDegree n
  let G := fc d l Bmat
  let ord : ℕ := Nat.card G
  let D : ℕ := NormalOrderSum G
  let E : ℕ := WeightedSquareCenter G
  have hm := paper_gamma_card n hn
  have hd : ∀ s, 3≤d s := by
    intro s
    have hh := paper_degree_lower n hn s
    have hB : 3≤paperB n := by unfold paperB; nlinarith
    exact hB.trans hh
  have hl : ∀ s, l s≤d s := paper_length_le_degree n hn l hlmain hlsmall
  have hlin : (Fintype.card (PaperGamma n))^2/4+8*Fintype.card (paperFactors n)+5+n≤linearExponent d := by
    rw [hm]
    rw [show (n^3)^2=n^6 by ring]
    have hh := paper_degree_square_sum_lower n hn hne
    simpa only [linearExponent,d,pow_two] using hh
  have hratio := family_E_ratio d l Bmat (paperB n) n hd hl (paper_degree_lower n hn) hBmat hlin
  have hcardS := paper_factor_count n hn
  have hexp : Real.exp ((Fintype.card (paperFactors n):ℝ)*256/(2:ℝ)^((paperB n)*(paperB n)))≤
      Real.exp (((2003*n:ℕ):ℝ)*256/(2:ℝ)^(n^4)) := by
    apply Real.exp_le_exp.mpr
    rw [show paperB n*paperB n=n^4 by unfold paperB; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcardS) (by norm_num)) (by positivity)
  have hEM : (E:ℝ)/(ord:ℝ)≤1+ε := hratio.trans ((add_le_add hexp le_rfl).trans hresidue.le)
  have hordpos : (0:ℝ)<ord := by
    exact_mod_cast (Nat.card_pos (α := G))
  have hE : (E:ℝ)≤(1+ε)*(ord:ℝ) := (div_le_iff₀ hordpos).1 hEM
  have hMD : ord<D := card_lt_D d l Bmat
  have hDE : D≤E := le_D_E d l Bmat
  have hME : ord<E := hMD.trans_le hDE
  have hwindow := ratio_window_of_sums (M := (ord:ℝ)) (d := (D:ℝ)) (e := (E:ℝ))
    hordpos (by exact_mod_cast hMD) (by exact_mod_cast hME) hε1
    (by exact_mod_cast hDE) hE
  have hupper := familyCard_upper d l Bmat (n^6/4+1000000000000*n^5)
    (by
      rw [hm]
      have hh := paper_total_exponent_upper n hn hne l hlmain hlsmall
      simpa only [moduleExponent,linearExponent,d,pow_two] using hh)
  have hlower := familyCard_lower d l Bmat (n^6/4)
    (by
      rw [hm]
      have hh := paper_total_exponent_lower n hn hne l
      simpa only [moduleExponent,linearExponent,d,pow_two] using hh)
  have hNreal : (N:ℝ)≤ord := by
    calc
      _ ≤ (n:ℝ) := by exact_mod_cast hN
      _ ≤ (2:ℝ)^(n^6/4) := by exact_mod_cast paper_center_power_ge n hn
      _ ≤ _ := hlower
  have hDupper : (D:ℝ)≤(2:ℝ)^(n^6/4+paperUpperCoefficient*n^5) := by
    have h2M : (E:ℝ)≤2*(ord:ℝ) := hE.trans (by nlinarith only [hε1,hordpos])
    calc
      _ ≤ (E:ℝ) := by exact_mod_cast hDE
      _ ≤ 2*(ord:ℝ) := h2M
      _ ≤ 2*(2:ℝ)^(n^6/4+1000000000000*n^5) := mul_le_mul_of_nonneg_left hupper (by norm_num)
      _ = (2:ℝ)^(n^6/4+1000000000000*n^5+1) := by rw [pow_succ]; ring
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        unfold paperUpperCoefficient
        have hh : 1≤n^5 := Nat.one_le_pow _ _ (by omega)
        omega
  have hJ := (paper_auxiliary_in_radius n hn).2
  have hU := (paper_auxiliary_in_radius n hn).1
  have hoddexp := paper_odd_exponent_bounds n
  have hdD : 2≤paperD n := by unfold paperD paperB; nlinarith
  have hDq : ((D:ℤ):ℚ)=2^(n^3)*(familyPolynomial d l Bmat).eval (1/2) := by
    simpa only [D,G,hm,Int.cast_natCast] using family_D_eq d l Bmat
  have hEq : ((E:ℤ):ℚ)=2^(n^3)*(familyPolynomial d l Bmat).eval 1 := by
    simpa only [E,G,hm,Int.cast_natCast] using family_E_eq d l Bmat hd
  have hJm : paperJ n≤n^3 := by
    have hh := paper_m_eq n (by omega : 10≤n)
    change 10*paperB n+paperJ n=n^3 at hh
    omega
  have hreal' : ∀ a : CoefficientArray (paperJ n), (∀ η j, |a η j|≤2^(2000*paperJ n)) →
      HasPolynomialSums ord (n^3) (familyPolynomial d l Bmat+
        deltaPolynomial (paperD n) (paperK n) (paperJ n) a) := by
    intro a ha
    have hh := hreal a (fun η j => (ha η j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2000 hJm)))
    have ho : ord=2^(n^3)*familyFactorCard d l := by
      simpa only [ord,G,hm] using familyGroup_card d l Bmat
    rwa [← ho] at hh
  have hxy := box_from_delta_realization (familyPolynomial d l Bmat) hdD hJ hoddexp.1 hoddexp.2 hU hDq hEq hreal'
  have hrr := (paper_auxiliary_fifth n hn).1
  have hrrL : paperR n<(paperUpperCoefficient+8)*n^5 := by
    have hh : n^5≤(paperUpperCoefficient+8)*n^5 := by unfold paperUpperCoefficient; omega
    exact hrr.trans_le hh
  apply quantitative_box_of_dyadic_bounds (A := n^6/4) (B := n^5) (J := paperUpperCoefficient)
    (r := paperR n) (d := (D:ℤ)) (e := (E:ℤ)) (by exact_mod_cast hNreal)
    (Nat.one_le_pow _ _ (by omega)) hL₀ hrrL (by exact_mod_cast (Nat.zero_le ord).trans_lt hMD)
    (by exact_mod_cast family_D_odd d l Bmat hd hBmat) (by exact_mod_cast hDupper)
    (by exact_mod_cast hR₀.trans hwindow.1) (by exact_mod_cast hwindow.2) hC hc hsize
  intro x y hx hy
  apply hxy x y
  · exact hx.trans (pow_le_pow_right₀ (by norm_num) (paper_radius_exponent n hn))
  · exact hy.trans (pow_le_pow_right₀ (by norm_num) (paper_radius_exponent n hn))

theorem paper_quantitative_boxes
    (hbase : ∀ᶠ n : ℕ in atTop, Even n → HasPaperRealization n) :
    ∀ N L₀ : ℕ, ∀ R₀ C : ℝ, ∀ k : ℕ, R₀<2 → 0<C →
      Nonempty (BoxPackage N L₀ R₀ C k) := by
  intro N L₀ R₀ C k hR₀ hC
  obtain ⟨ε,hε,hε1,hRε⟩ := small_positive_for_ratio hR₀
  obtain ⟨c,hcNat⟩ := exists_nat_ge C
  have hc : C≤(2:ℝ)^c := hcNat.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le)
  obtain ⟨nres,hnres⟩ := eventually_atTop.1 (residue_term_eventually 2003 ε hε)
  obtain ⟨nbase,hnbase⟩ := eventually_atTop.1 hbase
  let threshold := 4*(7+2*c+2*(paperUpperCoefficient+8)*k)
  let q := max 1000 (max N (max L₀ (max threshold (max nres nbase))))
  let n := 2*q
  have hn : 1000≤n := by dsimp only [n,q]; omega
  have hN : N≤n := by dsimp only [n,q]; omega
  have hL : L₀≤n := by dsimp only [n,q]; omega
  have ht : threshold≤n := by dsimp only [n,q]; omega
  have hr : nres≤n := by dsimp only [n,q]; omega
  have hb : nbase≤n := by dsimp only [n,q]; omega
  have hne : Even n := ⟨q,by dsimp only [n]; ring⟩
  have hn5 : n≤n^5 := by
    calc
      _ ≤ n*n^4 := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hL₀ : L₀≤(paperUpperCoefficient+8)*n^5 :=
    hL.trans (hn5.trans (Nat.le_mul_of_pos_left _ (by unfold paperUpperCoefficient; omega)))
  exact paper_quantitative_box_at hn hne hN hL₀ hε hε1 hRε (hnres n hr) hC hc
    (main_power_eventually n c paperUpperCoefficient k (by omega) ht) (hnbase n hb hne)

end SelectionLeinster
