import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.UpperMean
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Reduction
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Mertens

open Finset Filter Real
namespace IwaniecShift

private def inertWindow (z D : ℕ) := (Ico z D).filter (fun p => p.Prime ∧ p % 4 = 3)

private theorem main_gain_finite {T z D : ℕ} {c : ℝ} (hzD : z ≤ D)
    (hT : (D:ℝ) ≤ z*T) (hc : 0 ≤ c)
    (hupper : ∀ p : ℕ, ∀ y : ℝ, 1 < y → y ≤ T → c ≤ upperMain y p) :
    lowerMain D D + c*(∑ p ∈ inertWindow z D, 1/(p:ℝ)) ≤ lowerMain D z := by
  have aux (t : ℕ) (ht : z ≤ t) (htD : t ≤ D) :
      lowerMain D t + c*(∑ p ∈ inertWindow z t, 1/(p:ℝ)) ≤ lowerMain D z := by
    induction t,ht using Nat.le_induction with
    | base => simp [inertWindow]
    | succ p hzp ih =>
      have hpD : p < D := by omega
      have H := ih hpD.le
      by_cases hp : p.Prime ∧ p % 4 = 3
      · have hW : inertWindow z (p+1) = insert p (inertWindow z p) := by
          simp [inertWindow,← insert_Ico_right_eq_Ico_add_one hzp,filter_insert,hp]
        have hnot : p ∉ inertWindow z p := by simp [inertWindow]
        rw [hW,sum_insert hnot,lower_buchstab_step hp.1 hp.2 hpD]
        have hpr : (1:ℝ)<p := by exact_mod_cast hp.1.one_lt
        have hpos : 0 < (p:ℝ) := by linarith
        have hy : 1 < (D:ℝ)/p := (one_lt_div hpos).mpr (by exact_mod_cast hpD)
        have hyT : (D:ℝ)/p ≤ T := (div_le_iff₀ hpos).mpr (hT.trans (by
          rw [mul_comm (T:ℝ)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hzp) (by positivity)))
        have h := hupper p _ hy hyT
        have hwm : c*(1/(p:ℝ)) ≤ upperMain ((D:ℝ)/p) p / ((p:ℝ)-1) := by
          rw [mul_one_div]
          exact (div_le_div_of_nonneg_left hc (by linarith) (by linarith)).trans
            (div_le_div_of_nonneg_right h (by linarith))
        linarith only [H,hwm]
      · have hW : inertWindow z (p+1) = inertWindow z p := by
          simp [inertWindow,← insert_Ico_right_eq_Ico_add_one hzp,filter_insert,hp]
        rwa [hW,lower_buchstab_skip hp]
  exact aux D hzD le_rfl

private theorem endpoint_window {ε : ℝ} (he : 0 < ε) (he' : ε < 1/6) :
    ∀ᶠ N : ℕ in atTop, ε/4 ≤ ∑ p ∈ inertWindow (cutoff ε N) (level ε N), (1:ℝ)/p := by
  obtain ⟨K,_,hK⟩ := mertens_log_mod_four (a := 3) (Or.inr rfl)
  let a := 1/2-ε
  let b := 1/2-ε/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  let grow (x : ℝ) (hx : 0 < x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(grow a ha).eventually_ge_atTop 4,(grow b hb).eventually_ge_atTop 4,
      ht.eventually_ge_atTop ((4*Real.log 2+16*K)/ε),cutoff_geometry he he',eventually_ge_atTop (2:ℕ)]
    with N hA hB hlarge hg hN
  let D := level ε N
  let z := cutoff ε N
  let W := inertWindow z D
  let P (q : ℕ) := q.Prime ∧ q % 4 = 3
  let S (t : ℕ) := (Icc 2 t).filter P
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hlog := Real.log_pos hn
  change 4 ≤ (N:ℝ)^a at hA
  change 4 ≤ (N:ℝ)^b at hB
  have hzca : (N:ℝ)^a ≤ z := Nat.le_ceil _
  have hz : 4 ≤ z := by exact_mod_cast hA.trans hzca
  have hzD : z ≤ D := hg.2.1
  have hlow := Nat.lt_floor_add_one ((N:ℝ)^b)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le a)
  change (N:ℝ)^b < (D:ℝ)+1 at hlow
  change (z:ℝ) < (N:ℝ)^a+1 at hceil
  have hdl : (N:ℝ)^b/2 ≤ (D-1:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤D),Nat.cast_one]; linarith
  have hzl : ((z-1:ℕ):ℝ) ≤ (N:ℝ)^a := by
    rw [Nat.cast_sub (by omega : 1≤z),Nat.cast_one]; linarith
  have hLd := Real.log_le_log (by positivity : 0 < (N:ℝ)^b/2) hdl
  have hLz := Real.log_le_log (by exact_mod_cast (show 0 < z-1 by omega) : 0 < ((z-1:ℕ):ℝ)) hzl
  rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hn0] at hLd
  rw [Real.log_rpow hn0] at hLz
  have hu : S (z-1) ∪ W = S (D-1) := by
    ext p
    by_cases hp : P p <;> simp [S,W,inertWindow,P] at hp ⊢ <;> grind
  have hdis : Disjoint (S (z-1)) W := by
    apply disjoint_left.mpr; intro p h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Ico.mp (mem_filter.mp h2).1).1
    omega
  have hsum := sum_union (f := fun p : ℕ => Real.log p/p) hdis
  rw [hu] at hsum
  have hdM := (abs_le.mp (hK (D-1) (by omega))).1
  have hzM := (abs_le.mp (hK (z-1) (by omega))).2
  have hmass : (Real.log (D-1:ℕ)-Real.log (z-1:ℕ))/2 - 2*K ≤ ∑ p ∈ W, Real.log p/p := by
    dsimp only [S,P] at hsum; linarith only [hsum,hdM,hzM]
  have hDN : (D:ℝ) ≤ N := hg.2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le hn.le
    (by linarith : 1/2-ε/4 ≤ 1)).trans_eq (Real.rpow_one _))
  have hwt : (∑ p ∈ W, Real.log p/p) ≤ Real.log N * ∑ p ∈ W, (1:ℝ)/p := by
    rw [mul_sum]; apply sum_le_sum
    intro p hp
    have hpD := (mem_Ico.mp (mem_filter.mp hp).1).2
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.1.pos)
      ((by exact_mod_cast hpD.le : (p:ℝ) ≤ D).trans hDN)) (by positivity)
  change (4*Real.log 2+16*K)/ε ≤ Real.log N at hlarge
  have hh := (div_le_iff₀ he).mp hlarge
  apply le_of_mul_le_mul_left (a := Real.log N) _ hlog
  change Real.log N * (ε/4) ≤ Real.log N * ∑ p ∈ W, (1:ℝ)/p
  dsimp only [a,b] at hLd hLz
  linarith only [hh,hLd,hLz,hmass,hwt]

set_option maxHeartbeats 1200000 in
/-- Moving the cutoff below the level gives a positive square-root gain over the
diagonal lower sum, with an absolute constant for all allowed exponents. -/
theorem lower_gain_over_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      lowerMain (level ε N) (level ε N) + C * Real.sqrt ε / Real.sqrt (Real.log N) ≤
        lowerMain (level ε N) (cutoff ε N) := by
  obtain ⟨c,hc,hu⟩ := upper_residual_bound
  refine ⟨c/4,by positivity,?_⟩
  intro ε he he'
  have grow (x : ℝ) (hx : 0 < x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [endpoint_window he he',cutoff_geometry he he',(grow (ε/4) (by positivity)).eventually_ge_atTop 2,
      (grow ε he).eventually_ge_atTop 4,
      eventually_ge_atTop (2:ℕ)] with N hmass hg hsmall hpow hN
  let T := ⌊(N:ℝ)^ε⌋₊
  let z := cutoff ε N
  let D := level ε N
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hl := Real.log_pos hn
  change 2 ≤ (N:ℝ)^(ε/4) at hsmall
  change 4 ≤ (N:ℝ)^ε at hpow
  have hT : 2 ≤ T := (Nat.le_floor_iff (Real.rpow_nonneg hn0.le _)).mpr (by push_cast; linarith)
  have hTlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have hT' : (N:ℝ)^ε / 2 ≤ T := by
    have h := Nat.lt_floor_add_one ((N:ℝ)^ε); change (N:ℝ)^ε < (T:ℝ)+1 at h; linarith
  have hzR : (N:ℝ)^(1/2-ε) ≤ z := Nat.le_ceil _
  have hsplit : (N:ℝ)^(1/2-ε/4) = (N:ℝ)^(1/2-ε)*(N:ℝ)^(3*ε/4) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hsmall' : (N:ℝ)^(3*ε/4) ≤ (N:ℝ)^ε/2 := by
    have h := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hn0.le (3*ε/4))
    rw [← Real.rpow_add hn0,show 3*ε/4+ε/4=ε by ring] at h; linarith
  have hDT : (D:ℝ) ≤ z*T := hg.2.2.1.trans (hsplit.le.trans (mul_le_mul hzR (hsmall'.trans hT')
    (Real.rpow_nonneg hn0.le _) (Nat.cast_nonneg _)))
  have hfinite := main_gain_finite hg.2.1 hDT (div_nonneg hc.le (Real.sqrt_nonneg _)) (hu T · · hT)
  have hL := Real.log_le_log (by exact_mod_cast (show 0<T by omega) : (0:ℝ)<T) (Nat.floor_le (Real.rpow_nonneg hn0.le ε))
  rw [Real.log_rpow hn0] at hL
  have hs := Real.sqrt_le_sqrt hL
  rw [Real.sqrt_mul he.le] at hs
  have hs1 := Real.sqrt_pos.mpr he
  have hs2 := Real.sqrt_pos.mpr hl
  have hcoef : c / (Real.sqrt ε * Real.sqrt (Real.log N)) ≤ c / Real.sqrt (Real.log T) :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hTlog) hs
  refine le_trans (add_le_add le_rfl ?_) hfinite
  calc (c/4)*Real.sqrt ε / Real.sqrt (Real.log N)
      = (c / (Real.sqrt ε * Real.sqrt (Real.log N))) * (ε/4) := by
        field_simp; nlinarith only [Real.sq_sqrt he.le]
    _ ≤ _ := mul_le_mul hcoef hmass (by positivity) (by positivity)

end IwaniecShift
