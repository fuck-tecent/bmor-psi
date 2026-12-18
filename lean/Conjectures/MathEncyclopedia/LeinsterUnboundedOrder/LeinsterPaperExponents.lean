import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperDimensions

namespace SelectionLeinster

open BigOperators

theorem paper_small_degree_upper (n : ℕ) (hn : 1000≤n) (s : smalls n) :
    smallDegree n s≤10001*paperB n := by
  have hB : 1≤paperB n := by unfold paperB; exact Nat.one_le_pow _ _ (by omega)
  cases s with
  | inl s => change paperB n≤10001*paperB n; omega
  | inr s => change 10000*paperB n+(s.1:ℕ)≤10001*paperB n; have := s.1.isLt; omega

theorem paper_small_card (n : ℕ) (hn : 1000≤n) : Fintype.card (smalls n)≤2003*n := by
  have hh := paper_factor_count n hn
  have he : Fintype.card (paperFactors n)=1+Fintype.card (smalls n) := by
    simp only [Fintype.card_sum,Fintype.card_unit]
  rw [he] at hh
  omega

theorem paper_small_square_sum (n : ℕ) (hn : 1000≤n) :
    (∑ s : smalls n, smallDegree n s^2)≤2003*10001^2*n^5 := by
  calc
    _ ≤ ∑ _s : smalls n, (10001*paperB n)^2 := by
      apply Finset.sum_le_sum
      intro s _
      exact Nat.pow_le_pow_left (paper_small_degree_upper n hn s) _
    _ = Fintype.card (smalls n)*(10001*paperB n)^2 := by simp
    _ ≤ (2003*n)*(10001*paperB n)^2 := Nat.mul_le_mul_right _ (paper_small_card n hn)
    _ = _ := by unfold paperB; ring

theorem paper_square_half (n : ℕ) (hne : Even n) : (n^3/2)^2=n^6/4 := by
  obtain ⟨t,ht⟩ := hne
  have h3 : n^3=2*(4*t^3) := by rw [ht]; ring
  have h6 : n^6=4*(4*t^3)^2 := by rw [ht]; ring
  rw [h3,h6]
  simp

theorem paper_main_square_upper (n : ℕ) (hne : Even n) :
    mainDegree n^2≤n^6/4+10*n^3+100 := by
  have he := paper_square_half n hne
  have hh : 2*(n^3/2)≤n^3 := by have := Nat.div_mul_le_self (n^3) 2; omega
  unfold mainDegree
  nlinarith

theorem paper_main_degree_upper (n : ℕ) (hn : 1000≤n) : mainDegree n≤n^3 := by
  have hp : 1000^3≤n^3 := Nat.pow_le_pow_left hn _
  have hh : 2*(n^3/2)≤n^3 := by have := Nat.div_mul_le_self (n^3) 2; omega
  unfold mainDegree
  omega

theorem paper_degree_square_sum (n : ℕ) :
    (∑ s : paperFactors n, paperDegree n s^2)=
      mainDegree n^2+∑ s : smalls n, smallDegree n s^2 := by
  simp only [Fintype.sum_sum_type,paperDegree,Sum.elim_inl,Sum.elim_inr,
    Finset.univ_unique,Finset.sum_singleton]

theorem paper_total_exponent_upper (n : ℕ) (hn : 1000≤n) (hne : Even n)
    (l : paperFactors n→ℕ) (hmain : l (Sum.inl ())≤paperB n)
    (hsmall : ∀ s : smalls n, l (Sum.inr s)≤ smallDegree n s) :
    n^3+(∑ s : paperFactors n, 2*paperDegree n s*l s)+
      (∑ s : paperFactors n, paperDegree n s^2) ≤ n^6/4+1000000000000*n^5 := by
  have hm : 2*mainDegree n*l (Sum.inl ())≤2*n^5 := by
    calc
      _ ≤ 2*n^3*paperB n := by gcongr; exact paper_main_degree_upper n hn
      _ = _ := by unfold paperB; ring
  have hs : (∑ s : smalls n, 2*smallDegree n s*l (Sum.inr s))≤
      2*(∑ s : smalls n, smallDegree n s^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    calc
      _ ≤ 2*smallDegree n s*smallDegree n s := Nat.mul_le_mul_left _ (hsmall s)
      _ = _ := by ring
  have hsplit : (∑ s : paperFactors n, 2*paperDegree n s*l s)=
      2*mainDegree n*l (Sum.inl ())+∑ s : smalls n, 2*smallDegree n s*l (Sum.inr s) := by
    simp only [Fintype.sum_sum_type,paperDegree,Sum.elim_inl,Sum.elim_inr,
      Finset.univ_unique,Finset.sum_singleton]
  rw [hsplit,paper_degree_square_sum]
  have hs2 := paper_small_square_sum n hn
  have hm2 := paper_main_square_upper n hne
  have h2 : 111≤n^2 := by nlinarith
  have h3 : 1≤n^3 := Nat.one_le_pow _ _ (by omega)
  have hp : 111*n^3≤n^5 := by
    calc
      _ ≤ n^2*n^3 := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  nlinarith

theorem paper_degree_square_sum_lower (n : ℕ) (hn : 1000≤n) (hne : Even n) :
    n^6/4+8*Fintype.card (paperFactors n)+5+n≤
      ∑ s : paperFactors n, paperDegree n s^2 := by
  rw [paper_degree_square_sum]
  have hmain := paper_degree_lower n hn (Sum.inl ())
  change n^2≤n^3/2+10 at hmain
  have hh : 2*(n^3/2)≤n^3 := by have := Nat.div_mul_le_self (n^3) 2; omega
  have he := paper_square_half n hne
  have hc := paper_factor_count n hn
  have h2 : 1000*n≤n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have hmargin : 8*Fintype.card (paperFactors n)+5+n≤20*(n^3/2)+100 := by omega
  have hm : mainDegree n^2=n^6/4+20*(n^3/2)+100 := by
    unfold mainDegree
    rw [show (n^3/2+10)^2=(n^3/2)^2+20*(n^3/2)+100 by ring,he]
  rw [hm]
  omega

theorem paper_total_exponent_lower (n : ℕ) (hn : 1000≤n) (hne : Even n)
    (l : paperFactors n→ℕ) : n^6/4+2*Fintype.card (paperFactors n)≤
      n^3+(∑ s : paperFactors n, 2*paperDegree n s*l s)+
        (∑ s : paperFactors n, paperDegree n s^2) := by
  have hh := paper_degree_square_sum_lower n hn hne
  omega

theorem paper_length_le_degree (n : ℕ) (hn : 1000≤n)
    (l : paperFactors n→ℕ) (hmain : l (Sum.inl ())≤paperB n)
    (hsmall : ∀ s : smalls n, l (Sum.inr s)≤ smallDegree n s) :
    ∀ s, l s≤paperDegree n s := by
  intro s
  cases s with
  | inl s => cases s; exact hmain.trans (paper_degree_lower n hn (Sum.inl ()))
  | inr s => exact hsmall s

def paperR (n : ℕ) := n^3+(paperD n+1)*(paperK n+1)
def paperU (n : ℕ) := (paperD n+2)*(paperK n+1)
def paperJ (n : ℕ) := paperK n*paperB n

theorem paper_auxiliary_cubic (n : ℕ) (hn : 1000≤n) :
    paperR n≤10002*n^3 ∧ paperU n≤10002*n^3 := by
  have hk : paperK n+1≤n := by unfold paperK; omega
  have hB : 1≤paperB n := by unfold paperB; exact Nat.one_le_pow _ _ (by omega)
  have hd : paperD n+2≤10002*paperB n := by unfold paperD; omega
  have hd1 : paperD n+1≤10001*paperB n := by unfold paperD; omega
  constructor
  · unfold paperR
    calc
      _ ≤ n^3+(10001*paperB n)*n := by gcongr
      _ = _ := by unfold paperB; ring
  · unfold paperU
    calc
      _ ≤ (10002*paperB n)*n := by gcongr
      _ = _ := by unfold paperB; ring

theorem paper_auxiliary_fifth (n : ℕ) (hn : 1000≤n) :
    paperR n<n^5 ∧ paperU n≤n^5 := by
  have hc := paper_auxiliary_cubic n hn
  have h2 : 10003≤n^2 := by nlinarith
  have h3 : 0<n^3 := by positivity
  have hh : 10003*n^3≤n^5 := by
    calc
      _ ≤ n^2*n^3 := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  constructor <;> omega

theorem paper_auxiliary_in_radius (n : ℕ) (hn : 1000≤n) :
    paperU n≤paperJ n^2/4+1 ∧ 60≤paperJ n := by
  have hc := (paper_auxiliary_cubic n hn).2
  have hk : 100≤paperK n := by unfold paperK; omega
  have hj : 100*n^2≤paperJ n := by
    unfold paperJ paperB
    exact Nat.mul_le_mul_right _ hk
  have hjs : 10000*n^4≤paperJ n^2 := by
    calc
      _ = (100*n^2)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hj _
  have hnum : 40008≤10000*n := by omega
  have hp : 40008*n^3≤10000*n^4 := by
    calc
      _ ≤ (10000*n)*n^3 := Nat.mul_le_mul_right _ hnum
      _ = _ := by ring
  have h4 : paperU n*4≤paperJ n^2 := by nlinarith
  have hd := (Nat.le_div_iff_mul_le (by decide : 0<4)).2 h4
  have hB : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
  constructor <;> omega

theorem paper_radius_exponent (n : ℕ) (hn : 1000≤n) :
    n^6/4-6*n^5≤paperJ n^2/4+1-paperU n := by
  have hs := paper_radius_slack n (by omega : 20≤n)
  change n^6/4-5*n^5≤paperJ n^2/4 at hs
  have hU := (paper_auxiliary_fifth n hn).2
  omega

theorem paper_exponents_all (n : ℕ) (hn : 1000≤n) :
    paperR n<n^5 ∧ paperU n≤n^5 ∧
      n^6/4-6*n^5≤paperJ n^2/4+1-paperU n ∧
        paperU n≤paperJ n^2/4+1 ∧ 60≤paperJ n := by
  exact ⟨(paper_auxiliary_fifth n hn).1,(paper_auxiliary_fifth n hn).2,
    paper_radius_exponent n hn,(paper_auxiliary_in_radius n hn).1,(paper_auxiliary_in_radius n hn).2⟩

end SelectionLeinster
