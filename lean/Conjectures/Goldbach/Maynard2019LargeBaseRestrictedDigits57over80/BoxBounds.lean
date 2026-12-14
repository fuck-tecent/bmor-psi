import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Simultaneous

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

-- B is a convenient bound on the number of binary size classes.
def levels (X : ℕ) := 2 * (Nat.log 2 X + 3)
lemma levels_three (X : ℕ) : 3 ≤ levels X := by unfold levels; omega
lemma levels_big (X : ℕ) : 4*X < 2^(4*levels X) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  calc
    _ < 4 * 2^(Nat.log 2 X + 1) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = 2^(2+(Nat.log 2 X+1)) := by rw [pow_add 2 2]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold levels; omega)

lemma levels_pow (X : ℕ) : 4*(X:ℝ) < (2:ℝ)^(levels X) ∧ (X:ℝ)^2 < (2:ℝ)^(levels X) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  constructor
  · have ha : 4*X < 2^(levels X) := by
      calc
        _ < 4 * 2^(Nat.log 2 X + 1) := Nat.mul_lt_mul_of_pos_left h (by decide)
        _ = 2^(2+(Nat.log 2 X+1)) := by rw [pow_add 2 2]; norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold levels; omega)
    exact_mod_cast ha
  · have hh : X < 2^(Nat.log 2 X + 3) := h.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    unfold levels
    rw [mul_comm 2, pow_mul]
    exact pow_lt_pow_left₀ (by exact_mod_cast hh) (by positivity) (by decide)

lemma levels_dominated (C : ℝ) (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, C * (levels X : ℝ)^B ≤ (X:ℝ)^c := by
  let a := c/((B:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hg : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (n:ℝ)^a / 8 := by
    refine (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (p:=fun x : ℝ => Real.log x ≤ x^a/8) ?_
    filter_upwards [(isLittleO_log_rpow_atTop ha).bound (show (0:ℝ)<1/8 by norm_num),
      eventually_ge_atTop (0:ℝ)] with x h hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ x^a), Real.norm_eq_abs] at h
    linarith [le_abs_self (Real.log x)]
  filter_upwards [eventually_ge_atTop (1:ℕ), hg, ht.eventually (eventually_ge_atTop (max C 12))]
    with X hx hlog hlarge
  have hl : Real.log 2 * ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 X))
      (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    rw [Real.log_pow, mul_comm] at h
    exact h
  have hb : (levels X:ℝ) ≤ (X:ℝ)^a := by
    unfold levels
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X),
      (le_max_right C 12).trans hlarge]
  calc
    _ ≤ (X:ℝ)^a * ((X:ℝ)^a)^B := mul_le_mul ((le_max_left _ _).trans hlarge)
      (pow_le_pow_left₀ (by positivity) hb B) (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_succ', ← Real.rpow_mul_natCast (by positivity)]
      have he : a * (↑(B+1:ℕ):ℝ) = c := by
        unfold a
        push_cast
        field_simp
      rw [he]

def low (X : ℝ) := X^((71249:ℝ)/100000)
def cut (B A : ℕ) := (B:ℝ)^(100*A+1000)
def margin (X B : ℝ) (A : ℕ) := X/B^(A+4)

lemma slice_baseline {X L N S B : ℝ} (hb : 1 ≤ B) (hx : 1 ≤ X) (hl : 0 < L)
    (hn : 1 ≤ N) (hp : L*N ≤ 12*X)
    (hlo : X^((9:ℝ)/25) ≤ N) (hhi : N ≤ 3*X^((42495:ℝ)/100000))
    (hs : low X ≤ S) (hbig : 120000000*B ≤ X^((3:ℝ)/100000)) :
    800 ≤ S^2/(4000*B*L*N^2) ∧ 3 ≤ 12/L*N^2*(S^2/(4000*B*L*N^2)) := by
  have hX : 0 < X := by linarith
  have hN : 0 < N := by linarith
  have hB : 0 < B := by linarith
  have hs2 : X^((142498:ℝ)/100000) ≤ S^2 := by
    have hh := pow_le_pow_left₀ (by unfold low; positivity) hs 2
    unfold low at hh
    rw [← Real.rpow_mul_natCast hX.le, show 71249/100000 * (↑(2:ℕ):ℝ) = 142498/100000 by norm_num] at hh
    exact hh
  have h1 : L*N^2 ≤ 36*(X*X^((42495:ℝ)/100000)) := by
    have hh := mul_le_mul hp hhi hN.le (by positivity)
    linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ = 3200000 * B * (L*N^2) := by ring
      _ ≤ 120000000*B*(X*X^((42495:ℝ)/100000)) := by
        have h := mul_le_mul_of_nonneg_left h1 hB.le
        linarith [show 0 ≤ B*(X*X^((42495:ℝ)/100000)) by positivity]
      _ ≤ X^((3:ℝ)/100000)*(X*X^((42495:ℝ)/100000)) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = X^((142498:ℝ)/100000) := by
        rw [mul_comm X, ← Real.rpow_add_one hX.ne', ← Real.rpow_add hX]; norm_num
      _ ≤ _ := hs2
  · have hlb : L ≤ 12*X^((16:ℝ)/25) := by
      have hh := (mul_le_mul_of_nonneg_left hlo hl.le).trans hp
      rw [← le_div_iff₀ (by positivity), mul_div_assoc] at hh
      rwa [show (16:ℝ)/25 = 1-9/25 by norm_num,Real.rpow_sub hX,Real.rpow_one]
    have h2 : 1000*B*L^2 ≤ S^2 := by
      calc
        _ ≤ (120000000*B)*(X^((16:ℝ)/25))^2 := by
          have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlb 2) hB.le
          linarith [show 0 ≤ B*(X^((16:ℝ)/25))^2 by positivity]
        _ ≤ X^((3:ℝ)/100000)*(X^((16:ℝ)/25))^2 := mul_le_mul_of_nonneg_right hbig (by positivity)
        _ ≤ X^((142498:ℝ)/100000) := by
          rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
          exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ ≤ _ := hs2
    rw [show 12/L*N^2*(S^2/(4000*B*L*N^2)) = 3*S^2/(1000*B*L^2) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    linarith

def Qbox (X N K : ℝ) := 100*X/(N*K)
def Vbox (X N K : ℝ) := 3*X/(N^2*K)
def budget (X N K B : ℝ) (A : ℕ) := Qbox X N K / (10000000 * B^(2*A+10))

lemma Vbox_small {X B L N S K : ℝ} (hb : 1 ≤ B) (hx : 1 ≤ X) (hl : 0 < L)
    (hn : 1 ≤ N) (hp : L*N ≤ 12*X) (hlo : X^((9:ℝ)/25) ≤ N)
    (hs : low X ≤ S) (hbig : 120000000*B ≤ X^((3:ℝ)/100000))
    (hk : 0 < K) (hK : S^2/(4000*B*L*N^2) ≤ K) :
    Vbox X N K ≤ X^((1:ℝ)/4) := by
  have hX : 0 < X := by linarith
  have hN : 0 < N := by linarith
  have hB : 0 < B := by linarith
  have hs2 : X^((142498:ℝ)/100000) ≤ S^2 := by
    have hh := pow_le_pow_left₀ (by unfold low; positivity) hs 2
    unfold low at hh
    rw [← Real.rpow_mul_natCast hX.le, show 71249/100000 * (↑(2:ℕ):ℝ) = 142498/100000 by norm_num] at hh
    exact hh
  have hnum : 144000*B*X^2 ≤ X^((1:ℝ)/4)*N*S^2 := by
    calc
      _ ≤ X^((3:ℝ)/100000)*X^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ X^((1:ℝ)/4)*X^((9:ℝ)/25)*X^((142498:ℝ)/100000) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX, ← Real.rpow_add hX, ← Real.rpow_add hX]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlo (by positivity)) hs2
        (by positivity) (by positivity)
  have hb1 : 3*X*(4000*B*L)*N ≤ 144000*B*X^2 := by
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 12000*B*X)]
  have h2 := (div_le_iff₀ (by positivity : 0 < 4000*B*L*N^2)).mp hK
  apply (div_le_iff₀ (by positivity : 0 < N^2*K)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4000*B*L*N)
  linarith only [hb1,hnum,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ X^((1:ℝ)/4)*N)]

lemma Vbox_budget {X B N K : ℝ} {A : ℕ} (hx : 1 ≤ X) (hb : 1 ≤ B) (hn : 1 ≤ N)
    (hlo : X^((9:ℝ)/25) ≤ N) (hk : 0 < K)
    (hloss : 10000000*B^(2*A+10) ≤ X^((3:ℝ)/100)) :
    X^((33:ℝ)/100) * Vbox X N K ≤ budget X N K B A := by
  have hX : 0 < X := by linarith
  have hN : 0 < N := by linarith
  have hB : 0 < B := by linarith
  have he : X^((33:ℝ)/100) * (10000000*B^(2*A+10)) ≤ N := by
    refine (mul_le_mul_of_nonneg_left hloss (by positivity:
      0 ≤ X^((33:ℝ)/100))).trans ?_
    rw [← Real.rpow_add hX, show (33:ℝ)/100+3/100=9/25 by norm_num]
    exact hlo
  unfold Vbox budget Qbox
  field_simp
  linarith

lemma budget_close {X L N B K C F S : ℝ} {A : ℕ}
    (hx : 0 < X) (hl : 0 < L) (hn : 0 < N) (hb : 0 < B) (hk : 0 < K)
    (hp : L*N ≤ 12*X)
    (h : (C*S)^2/(4000*B^2*L*N^2*K) * F^2 ≤ 2*budget X N K B A) :
    C * F * S ≤ margin X B A := by
  unfold budget Qbox at h
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold margin; positivity)
  rw [div_mul_eq_mul_div, div_div, ← mul_div_assoc, div_le_div_iff₀
    (by positivity) (by positivity)] at h
  unfold margin
  rw [div_pow, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 10000000*B^2*N*K)
  have he : B^(2*A+10) = (B^(A+4))^2*B^2 := by
    rw [← pow_mul, ← pow_add, show 2*A+10 = (A+4)*2+2 by omega]
  rw [he] at h
  linarith only [h, mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 800000*X*B^2*N*K),
    show 0 ≤ X^2 * B^2 * N*K by positivity]

lemma Qbox_budget {Q B J C : ℝ} {A : ℕ}
    (hb : 1 ≤ B) (hj : 0 ≤ J) (hj' : J ≤ B) (hc : 0 ≤ C)
    (hC : 10000000*C ≤ B^8) (hq : B^(100*A+1000) ≤ Q) :
    J^2 * (C * Q^((49:ℝ)/50)) ≤ Q/(10000000*B^(2*A+10)) := by
  have hB : 0 < B := by linarith
  have hQ : 0 < Q := (pow_pos hB _).trans_le hq
  have he : B^(2*A+20) ≤ Q^((1:ℝ)/50) := by
    have hh := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ)≤1/50)
    rw [← Real.rpow_natCast_mul hB.le, show (↑(100*A+1000:ℕ):ℝ)*(1/50) =
      ↑(2*A+20:ℕ) by push_cast; ring, Real.rpow_natCast] at hh
    exact hh
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = J^2 * (10000000*C)* B^(2*A+10) * Q^((49:ℝ)/50) := by ring
    _ ≤ B^2 * B^8 * B^(2*A+10) * Q^((49:ℝ)/50) := by gcongr
    _ = B^(2*A+20) * Q^((49:ℝ)/50) := by
      rw [← pow_add,← pow_add,show 2+8+(2*A+10)=2*A+20 by omega]
    _ ≤ Q^((1:ℝ)/50) * Q^((49:ℝ)/50) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← Real.rpow_add hQ]; norm_num

def minor (X : ℕ) (A : ℕ) (a : ℕ) : Prop :=
  ¬∃ d : ℕ, ∃ u : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ cut (levels X) A ∧
      |(d:ℝ)*a - (X:ℝ)*u| ≤ cut (levels X) A

def W (q m k a : ℕ) := F q m k ((a:ℝ)/(q:ℝ)^k)

lemma minor_sim_bound {q m k A : ℕ} {Q f : ℝ} {E : Finset ℕ} {T : Finset (ℕ × ℕ)}
    (hb : MassBound q m (36/125)) (hm : 0 < m) (hmq : m ≤ q)
    (hQ : 0 < Q) (hx : 2*Q ≤ (q:ℝ)^k)
    (hC : 10000000*simConstant q ≤ (levels (q^k):ℝ)^8)
    (hf : 0 ≤ f)
    (hE : E ⊆ range (q^k))
    (hF : ∀ a ∈ E, f ≤ W q m k a) (hmin : ∀ a ∈ E, minor (q^k) A a)
    (ht : ∀ p ∈ T, p.1 ∈ E ∧ p.2 ∈ E ∧ simultaneous (q^k) Q p.1 p.2) :
    (T.card:ℝ)*f^2 ≤ Q / (10000000*(levels (q^k):ℝ)^(2*A+10)) := by
  have hB : (1:ℝ) ≤ levels (q^k) := by
    exact_mod_cast (by have := levels_three (q^k); omega : 1 ≤ levels (q^k))
  by_cases hq : cut (levels (q^k)) A ≤ Q
  · have h1 : 1 ≤ Q := (one_le_pow₀ hB).trans hq
    have hsub : T ⊆ simultaneousSet (q^k) Q := by
      intro p hp
      obtain ⟨ha, hb', h⟩ := ht p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hE ha,hE hb'⟩,h⟩
    have hd : ((dyads (q^k)).card:ℝ) ≤ levels (q^k) := by
      apply Nat.cast_le.mpr
      simp only [dyads, levels, card_range]
      omega
    calc
      _ = ∑ _p ∈ T, f^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, W q m k p.1 * W q m k p.2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨ha,hb',_⟩ := ht p hp
        rw [sq]
        exact mul_le_mul (hF _ ha) (hF _ hb') hf (F_nonneg _ _ _ _)
      _ ≤ ∑ p ∈ simultaneousSet (q^k) Q, W q m k p.1 * W q m k p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
          mul_nonneg (F_nonneg _ _ _ _) (F_nonneg _ _ _ _))
      _ ≤ _ := (simultaneous_weighted hb hm hmq h1 hx).trans
        (Qbox_budget hB (by positivity) hd (simConstant_pos hb.base).le hC hq)
  · have hz : T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨ha,_,d,u,v,hd,hu,hv,_⟩ := ht p hp
      exact hmin _ ha ⟨d,u,hd,hu.trans (le_of_not_ge hq),hv.trans (le_of_not_ge hq)⟩
    rw [hz,card_empty,Nat.cast_zero,zero_mul]
    positivity

def PlaneGoal (q m k : ℕ) : Prop :=
  ∀ V : ℕ, 1 ≤ V → V^4 ≤ q^k →
    (∑ p ∈ planeSet (q^k) V, W q m k p.1 * W q m k p.2) ≤
      ((q:ℝ)^k)^((33:ℝ)/100) * (V:ℝ)

lemma minor_plane_bound {q m k : ℕ} {E : Finset ℕ} {T : Finset (ℕ × ℕ)}
    {V f : ℝ} (hp : PlaneGoal q m k)
    (hv : 0 ≤ V) (hv' : V ≤ ((q:ℝ)^k)^((1:ℝ)/4))
    (hf : 0 ≤ f) (hE : E ⊆ range (q^k)) (hF : ∀ a ∈ E, f ≤ W q m k a)
    (ht : ∀ p ∈ T, p.1 ∈ E ∧ p.2 ∈ E)
    (he : V < 1 → T = ∅)
    (hfloor : ∀ p ∈ T, plane (q^k) ⌊V⌋₊ p.1 p.2) :
    (T.card:ℝ) * f^2 ≤ ((q:ℝ)^k)^((33:ℝ)/100) * V := by
  rcases lt_or_ge V 1 with h|h
  · rw [he h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have h1 : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by simpa using h)
  have h4 : ⌊V⌋₊^4 ≤ q^k := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.floor_le hv).trans hv') 4
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ)/4*(↑(4:ℕ):ℝ)=1 by norm_num, Real.rpow_one] at hh
    exact_mod_cast hh
  have hsub : T ⊆ planeSet (q^k) ⌊V⌋₊ := by
    intro p hp'
    obtain ⟨ha,hb⟩ := ht p hp'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hE ha,hE hb⟩, hfloor p hp'⟩
  calc
    _ = ∑ _p ∈ T, f^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ T, W q m k p.1 * W q m k p.2 := by
      apply sum_le_sum
      intro p hp'
      obtain ⟨ha,hb⟩ := ht p hp'
      rw [sq]
      exact mul_le_mul (hF _ ha) (hF _ hb) hf (F_nonneg _ _ _ _)
    _ ≤ ∑ p ∈ planeSet (q^k) ⌊V⌋₊, W q m k p.1 * W q m k p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        mul_nonneg (F_nonneg _ _ _ _) (F_nonneg _ _ _ _))
    _ ≤ _ := (hp _ h1 h4).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hv) (by positivity))

def Fine (q m : ℕ) : Prop := MassBound q m (23/80 + 1/1000000)

lemma Fine.coarse {q m : ℕ} (h : Fine q m) : MassBound q m (36/125) :=
  ⟨h.base, by norm_num, h.growth.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h.base.le : (1:ℝ) ≤ q) (by norm_num))⟩

structure Ready (q m k A : ℕ) : Prop where
  fine : Fine q m
  mpos : 0 < m
  mle : m ≤ q
  plane : PlaneGoal q m k
  xbig : 4 ≤ q^k
  nbig : 4 ≤ ((q:ℝ)^k)^((9:ℝ)/25)
  denom : 10000000*simConstant q ≤ (levels (q^k):ℝ)^8
  grow : 120000000*(levels (q^k):ℝ) ≤ ((q:ℝ)^k)^((3:ℝ)/100000)
  loss : 10000000*(levels (q^k):ℝ)^(2*A+10) ≤ ((q:ℝ)^k)^((3:ℝ)/100)
  tail : 100*(levels (q^k):ℝ)^(A+4) ≤ ((q:ℝ)^k)^((9:ℝ)/1000000)

lemma eventually_ready {q m : ℕ} (hf : Fine q m) (hmp : 0 < m) (hmq : m ≤ q)
    (A : ℕ) : ∀ᶠ k : ℕ in atTop, Ready q m k A := by
  have hq := hf.base
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  have hlarge : ∀ᶠ k : ℕ in atTop,
      10000000*simConstant q ≤ (levels (q^k):ℝ)^8 := by
    filter_upwards [(tendsto_pow_atTop (α:=ℝ) (by decide : 8 ≠ 0) |>.comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10000000*simConstant q))] with k hk
    have hl : k ≤ Nat.log 2 (q^k) :=
      Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left hq k)
    have hd : k ≤ levels (q^k) := by unfold levels; omega
    exact le_trans hk (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hd) 8)
  have hh : Tendsto (fun k : ℕ => ((q:ℝ)^k)^((9:ℝ)/25)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/25)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq : (1:ℝ)<q))
  filter_upwards [plane_power hf.coarse hmp hmq, ht.eventually (eventually_ge_atTop 4),
    hh.eventually (eventually_ge_atTop 4), hlarge,
    ht.eventually (levels_dominated 120000000 1 (by norm_num : (0:ℝ)<3/100000)),
    ht.eventually (levels_dominated 10000000 (2*A+10) (by norm_num : (0:ℝ)<3/100)),
    ht.eventually (levels_dominated 100 (A+4) (by norm_num : (0:ℝ)<9/1000000))]
    with k hp hx hn hc hg hl ht'
  refine ⟨hf,hmp,hmq,hp,hx,hn,hc,?_,?_,?_⟩
  · simpa only [pow_one,Nat.cast_pow] using hg
  · simpa only [Nat.cast_pow] using hl
  · simpa only [Nat.cast_pow] using ht'

lemma fine_exists :
    ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q → Fine q m ∧ 0 < m := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  obtain ⟨T,hT⟩ := eventually_atTop.mp (log_loss he)
  refine ⟨max T 16,le_max_right _ _,?_⟩
  intro q m hq hm _
  have hq1 : 1 < q := by omega
  have hp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.ceil_le.mp hm)
  exact ⟨massBound_of_scale hq1 he hm (hT q (by omega)), by exact_mod_cast hp⟩

lemma scale_level {x : ℝ} {B : ℕ} (hx : 1 ≤ x) (hb : x < (2:ℝ)^B) :
    ∃ i ∈ range B, scale i ≤ x ∧ x ≤ 2*scale i := by
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  have hil := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hi.trans_lt hb)
  exact ⟨i,mem_range.mpr hil,hi,by rw [pow_succ'] at hi'; exact hi'.le⟩

def frequencyLevel (i : ℕ) : ℝ := 1/(2*scale i)
def amplitudeLevel (X : ℝ) (j : ℕ) := low X * scale j
def window (X : ℝ) (S w : ℕ → ℝ) (ij : ℕ × ℕ) (a : ℕ) :=
    frequencyLevel ij.1 ≤ w a ∧ w a ≤ 2*frequencyLevel ij.1 ∧
    amplitudeLevel X ij.2 ≤ S a ∧ S a ≤ 2*amplitudeLevel X ij.2

lemma frequency_cover {X : ℕ} (hx : 1 ≤ X) {S w : ℕ → ℝ} {a : ℕ}
    (hw : 1/(X:ℝ)^2 ≤ w a) (hw' : w a ≤ 1)
    (hs : low X ≤ S a) (hs' : S a ≤ 4*X) :
    ∃ ij ∈ (range (levels X)) ×ˢ (range (levels X)), window X S w ij a := by
  have hX : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < w a := (by positivity : (0:ℝ) < 1/(X:ℝ)^2).trans_le hw
  have hf : 1 / w a ≤ (X:ℝ)^2 := (one_div_le (by positivity) hp).mp hw
  have hl : 1 ≤ low X := Real.one_le_rpow hX (by norm_num)
  have hl' : 0 < low X := lt_of_lt_of_le zero_lt_one hl
  obtain ⟨i,hi,hi1,hi2⟩ := scale_level ((one_le_div hp).mpr hw') (hf.trans_lt (levels_pow X).2)
  have hle : S a / low X ≤ 4*X :=
    (div_le_self (hl'.le.trans hs) hl).trans hs'
  obtain ⟨j,hj,hj1,hj2⟩ := scale_level ((one_le_div hl').mpr hs) (hle.trans_lt (levels_pow X).1)
  have hsi : 0 < scale i := zero_lt_one.trans_le (scale_one i)
  refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_,?_,?_,?_⟩
  · unfold frequencyLevel
    dsimp only
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hp).mp hi2
  · unfold frequencyLevel
    dsimp only
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ hp).mp hi1]
  · unfold amplitudeLevel
    dsimp only
    rw [mul_comm]
    exact (le_div_iff₀ hl').mp hj1
  · unfold amplitudeLevel
    dsimp only
    linarith [(div_le_iff₀ hl').mp hj2]

def LevelBound (X : ℕ) (A : ℕ) (S w : ℕ → ℝ) (E : Finset ℕ) : Prop :=
  ∀ (T : Finset ℕ), T ⊆ E → T.Nonempty → ∀ f t : ℝ, 0 < f → low X ≤ t →
    (∀ a ∈ T, f ≤ w a) → (∀ a ∈ T, t ≤ S a) →
    (T.card:ℝ)*f*t ≤ margin X (levels X) A

lemma high_total {X A : ℕ} (hx : 1 ≤ X) {S w : ℕ → ℝ} {E : Finset ℕ}
    (hb : LevelBound X A S w E) (hw : ∀ a, 0 ≤ w a) (hw' : ∀ a, w a ≤ 1)
    (hs : ∀ a, 0 ≤ S a) (hs' : ∀ a, S a ≤ 4*X) :
    let T := E.filter (fun a => 1/(X:ℝ)^2 ≤ w a ∧ low X ≤ S a)
    ∑ a ∈ T, w a * S a ≤ (levels X:ℝ)^2 * (4*margin X (levels X) A) := by
  intro T
  let R := (range (levels X)) ×ˢ (range (levels X))
  have hc : (R.card:ℝ) = (levels X:ℝ)^2 := by simp [R,sq]
  rw [← hc]
  refine cover_weight _ _ (window X S w) _ (fun a => mul_nonneg (hw a) (hs a)) _ ?_ ?_
  · intro a ha
    obtain ⟨h1,h2⟩ := (mem_filter.mp ha).2
    exact frequency_cover hx h1 (hw' _) h2 (hs' _)
  intro ij _
  let W' := T.filter (window X S w ij)
  have hn : 0 ≤ margin X (levels X) A := by unfold margin; positivity
  by_cases ht : W'.Nonempty
  · have hl : 0 ≤ low X := by unfold low; positivity
    have hlevel := hb W' ((filter_subset _ _).trans (filter_subset _ _)) ht
      (frequencyLevel ij.1) (amplitudeLevel X ij.2)
      (by unfold frequencyLevel scale; positivity)
      (le_mul_of_one_le_right hl (scale_one _))
      (fun _ ha => (mem_filter.mp ha).2.1)
      (fun _ ha => (mem_filter.mp ha).2.2.2.1)
    calc
      _ ≤ ∑ _a ∈ W', 2*frequencyLevel ij.1 * (2*amplitudeLevel X ij.2) := by
        apply sum_le_sum
        intro a ha
        have hf := (mem_filter.mp ha).2.2.1
        exact mul_le_mul hf (mem_filter.mp ha).2.2.2.2 (hs a) ((hw a).trans hf)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith
  · have he := not_nonempty_iff_eq_empty.mp ht
    change ∑ a ∈ W', w a * S a ≤ _
    rw [he,sum_empty]
    positivity

lemma total_bound {q m k A : ℕ} (hr : Ready q m k A)
    {S : ℕ → ℝ} {E : Finset ℕ} (hE : E ⊆ range (q^k))
    (hb : LevelBound (q^k) A S (W q m k) E)
    (hs : ∀ a, 0 ≤ S a) (hs' : ∀ a, S a ≤ 4 * (↑(q^k:ℕ):ℝ)) :
    ∑ a ∈ E, W q m k a * S a ≤ (↑(q^k:ℕ):ℝ)/(levels (q^k):ℝ)^A := by
  let X := (↑(q^k:ℕ):ℝ)
  let B := (levels (q^k):ℝ)
  let w := W q m k
  let T := E.filter (fun a => 1/X^2 ≤ w a ∧ low X ≤ S a)
  have hx := hr.xbig
  have hx' : (1:ℝ) ≤ X := by
    unfold X
    exact_mod_cast (show 1 ≤ q^k by omega)
  have hx0 : 0 < X := by linarith
  have hb' : 3 ≤ B := by unfold B; exact_mod_cast levels_three (q^k)
  have hB : 0 < B := by linarith
  have hw : ∀ a, 0 ≤ w a := fun _ => F_nonneg _ _ _ _
  have hp : 0 < q := lt_trans Nat.zero_lt_one hr.fine.base
  have hw' : ∀ a, w a ≤ 1 := fun _ => F_le_one hp hr.mpos hr.mle _ _
  have ht : ∑ a ∈ T, w a * S a ≤ B^2 * (4*margin X B A) :=
    high_total (by omega) hb hw hw' hs hs'
  have ha : ∑ a ∈ E, w a * low X ≤ X^((999991:ℝ)/1000000) := by
    have hh : ∑ a ∈ E, w a ≤ X^((23:ℝ)/80 + 1/1000000) := by
      apply le_trans (sum_le_sum (fun a ha => F_grid_le_G hp hr.mpos hr.mle k a (mem_range.mp (hE ha))))
      simpa only [X,Nat.cast_pow] using mass_all hr.fine E hE
    rw [← sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hh (by unfold low; positivity : 0 ≤ low X))
    unfold low
    rw [← Real.rpow_add hx0]
    norm_num
  have hc : ∑ _a ∈ E, 4/X ≤ 4 := by
    have hcard : (E.card:ℝ) ≤ X := Nat.cast_le.mpr (by simpa using card_le_card hE)
    rw [sum_const,nsmul_eq_mul, ← mul_div_assoc,div_le_iff₀ hx0]
    linarith
  have hu : ∑ a ∈ E, w a * S a ≤ B^2*(4*margin X B A)+X^((999991:ℝ)/1000000)+4 := by
    apply le_trans _ (add_le_add (add_le_add ht ha) hc)
    unfold T
    rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    have hl : 0 ≤ low X := by unfold low; positivity
    have hn := hw a
    split
    next => exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    next h =>
      rw [zero_add]
      rcases not_and_or.mp h with h|h
      · apply le_add_of_nonneg_of_le (by positivity)
        have hh := mul_le_mul (le_of_not_ge h) (hs' a) (hs a) (by positivity)
        refine hh.trans_eq ?_
        change 1/X^2 * (4*X) = 4/X
        field_simp
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_of_not_ge h) hn) (by positivity)
  have hloss : 100*B^(A+4) ≤ X^((9:ℝ)/1000000) := by simpa only [X,B,Nat.cast_pow] using hr.tail
  have hscale : 100 * X^((999991:ℝ)/1000000) ≤ margin X B A := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (100*B^(A+4))*X^((999991:ℝ)/1000000) := by ring
      _ ≤ X^((9:ℝ)/1000000)*X^((999991:ℝ)/1000000) :=
        mul_le_mul_of_nonneg_right hloss (by positivity)
      _ = X := by rw [← Real.rpow_add hx0]; norm_num
  have h1 := Real.one_le_rpow hx' (by norm_num : (0:ℝ) ≤ 999991/1000000)
  have hbud : X/B^A = B^4*margin X B A := by
    unfold margin
    rw [pow_add]; field_simp
  change ∑ a ∈ E, w a * S a ≤ X/B^A
  rw [hbud]
  apply hu.trans
  have hm : 0 ≤ margin X B A := by linarith
  have hh : 4*B^2+1 ≤ B^4 := by
    have haux : 0 ≤ (B^2-9)*(B^2+5) := by apply mul_nonneg <;> nlinarith
    nlinarith
  linarith only [hscale,h1,mul_le_mul_of_nonneg_right hh hm]

end
end LargeBaseDigits
