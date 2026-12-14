import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Displacement
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Faces

section

/-! Compare each discrete weight with an integrable expression at every point of its displaced cell. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical
open WangS7.Poly MeasureTheory
open scoped ENNReal
variable {n : ℕ} {z : Zone} {w : Fin n → ℝ} {y : Vec (n+1)}

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

def ask (z : Zone) (p : ℝ) : ℝ :=
  4/(z.depth (lo p)-1/1000000) - (399/100)/(58250/100000-lo p) + 1/10^7

def Contains (z : Zone) (P : Set (Vec (n+1))) : Prop :=
  ∀ j < nGrid, ∀ x : Fin n → ℝ, Region z (b j) (List.ofFn x) →
    ∀ y : Vec (n+1), y 0 ∈ Set.Ioc (a j) (b j) →
      (∀ l : Fin n, x l - 1/10^7 ≤ y l.succ ∧ y l.succ ≤ x l) →
      Antitone (fun l : Fin n => y l.succ) → y ∈ P

def Priced (z : Zone) (F : Fee (n+1)) (P : Set (Vec (n+1))) : Prop :=
  ∀ j < nGrid, ∀ x : Fin n → ℝ, Region z (b j) (List.ofFn x) →
    (∀ l, 0 < x l) → ∀ y : Vec (n+1), y 0 ∈ Set.Ioc (a j) (b j) →
      (∀ l : Fin n, x l - 1/10^7 ≤ y l.succ ∧ y l.succ ≤ x l) →
      Antitone (fun l : Fin n => y l.succ) →
      y ∈ P ∧ ask z (b j + ∑ l, x l)/(b j * ∏ l, x l) ≤ F.cost y

theorem mark_gap (j : ℕ) : b j - a j = 337/3276800 := by unfold b a; ring

theorem mark_valid (hj : j < nGrid) (h : Region z (b j) (List.ofFn w))
    (hy : y 0 ∈ Set.Ioc (a j) (b j))
    (hw : ∀ l : Fin n, w l - 1/10^7 ≤ y l.succ ∧ y l.succ ≤ w l) :
    Positive y ∧ (∏ i, y i) ≤ b j * ∏ l, w l := by
  have hp : 0 < y 0 := by linarith only [hy.1,(interval_bounds hj).1]
  have hl (l : Fin n) : 0 < y l.succ := by
    have hh := h.small (List.mem_ofFn.mpr (Set.mem_range_self l))
    linarith only [hh,(hw l).1]
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ l => exact hl l
  rw [Fin.prod_univ_succ]
  exact mul_le_mul hy.2 (prod_le_prod₀ (fun l _ => (hl l).le) (fun l _ => (hw l).2))
    (prod_nonneg fun l _ => (hl l).le) (hp.le.trans hy.2)

theorem mark_distance (hn : n ≤ 6) (hy : y 0 ∈ Set.Ioc (a j) (b j))
    (hw : ∀ l : Fin n, w l - 1/10^7 ≤ y l.succ ∧ y l.succ ≤ w l) :
    (∑ i, y i) ≤ b j + ∑ l,w l ∧ b j + (∑ l,w l) ≤ (∑ i, y i) + 104/1000000 := by
  rw [Fin.sum_univ_succ]
  refine ⟨add_le_add hy.2 (sum_le_sum fun i _ => (hw i).2),?_⟩
  have hs := sum_le_sum (s:=univ) fun i _ => (hw i).1
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hn' : (n:ℝ) ≤ 6 := by exact_mod_cast hn
  linarith only [hs,hn',mark_gap j,hy.1]

theorem cost_with_density {p c : ℝ} (hh : p ≤ c) (hc : 0 ≤ c)
    (hy : Positive y) (hp : (∏ i, y i) ≤ b j * ∏ l, w l) :
    p / (b j * ∏ l, w l) ≤ c * density y := by
  have hv : 0 < ∏ i, y i := prod_pos fun i _ => hy i
  rw [density,← div_eq_mul_inv]
  exact div_le_div₀ hc hh hv hp

def flat (n : ℕ) : Fee n where
  cost y := 2108 * density y
  Good := Positive
  nonneg hy := mul_nonneg (by norm_num) (density_pos hy).le
  meas := by
    simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2108)]
    exact measurable_const.mul (density_meas n)
  average w x hw hs hx := by
    refine (mul_le_mul_of_nonneg_left (density_bound w x hw hs hx)
      (by norm_num : (0:ℝ) ≤ 2108)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem flat_bound {P : Set (Vec n)} {b₀ : ℝ} (h : (Fee.plain n).content P ≤ ENNReal.ofReal b₀) :
    (flat n).content P ≤ ENNReal.ofReal (2108*b₀) := by
  simp only [Fee.content,flat,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2108)]
  rw [lintegral_const_mul _ (density_meas n)]
  exact mul_le_mul_of_nonneg_left h bot_le

theorem price_light {P : Set (Vec (n+1))} (hd : z.depth = light)
    (hc : Contains z P) : Priced z (flat (n+1)) P := by
  intro j hj x hr _ y hy hw ho
  obtain ⟨hp,hb⟩ := mark_valid hj hr hy hw
  refine ⟨hc j hj x hr y hy hw ho,cost_with_density ?_ (by norm_num : (0:ℝ) ≤ 2108) hp hb⟩
  have hi := hr.ok.sum
  rw [List.sum_ofFn,hd,light] at hi
  have hq : 0 ≤ (399/100)/(58250/100000-lo (b j + ∑ l, x l)) :=
    div_nonneg (by norm_num) (by linarith only [hi])
  rw [ask,hd,light]
  linarith only [hq]

end WangS3.Slices
end

end

section

/-! The continuous upper bound retains the difference of the principal prices as a sum of two positive densities. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical
open WangS7.Poly MeasureTheory
open scoped ENNReal
variable {n : ℕ} {z : Zone} {w : Fin n → ℝ} {y : Vec (n+1)}

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

def rebate (n : ℕ) : Fee n :=
  Fee.net n ((582505:ℝ)/1000000) ((564674:ℝ)/1000000)
    ((10000:ℝ)/1000000) ((71324:ℝ)/1000000) (by positivity) (by positivity)

def cash (r : ℝ) := 4/(564674/1000000-r) - (399/100)/(582505/1000000-r)

private theorem diff_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : y=x+17831/1000000) : 4/x-(399/100)/y =
      (10000/1000000)/y + (71324/1000000)/x/y := by
  field_simp
  linarith only [he]

private theorem buffer {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : x*y ≤ 1)
    (he : x+11/1000000 ≤ y) : 4/y+1/10^7 ≤ 4/x := by
  field_simp
  linarith only [hh,he]

theorem exact_fee {r : ℝ} (hr : r ≤ 564/1000) :
    0 ≤ cash r ∧ cash r =
      (10000/1000000)/(582505/1000000-r) +
      (71324/1000000)/(564674/1000000-r)/(582505/1000000-r) := by
  have h₁ : 0 < 564674/1000000-r := by linarith
  have h₂ : 0 < 582505/1000000-r := by linarith
  have he : cash r = (10000/1000000)/(582505/1000000-r) +
      (71324/1000000)/(564674/1000000-r)/(582505/1000000-r) := by
    exact diff_identity h₁ h₂ (by ring)
  exact ⟨by rw [he]; positivity,he⟩

theorem cash_bound {r p : ℝ} (hl : 0 ≤ r) (hu : r ≤ p)
    (hg : p ≤ r + 104/1000000) (hp : p ≤ 564/1000) (hz : z.depth = deep) :
    ask z p ≤ cash r := by
  obtain ⟨ha,hb⟩ := tight_round (hl.trans hu)
  have h₁ : 0 < 564674/1000000-r := by linarith
  have h₂ : 0 < 582505/1000000-r := by linarith
  have h₃ : 0 < 56479/100000-lo p-1/1000000 := by linarith
  have h₄ : 0 < 58250/100000-lo p := by linarith
  have hf : 4/(56479/100000-lo p-1/1000000) + 1/10^7 ≤ 4/(564674/1000000-r) := by
    have hj : (56479/100000-lo p-1/1000000)*(564674/1000000-r) ≤ 1 := by
      have hm : 0 ≤ lo p := by unfold lo; positivity
      exact (mul_le_of_le_one_left h₁.le (by linarith)).trans (by linarith)
    exact buffer h₁ h₃ (by rwa [mul_comm]) (by linarith only [ha,hg])
  have hd : (399/100)/(582505/1000000-r) ≤ (399/100)/(58250/100000-lo p) :=
    div_le_div_of_nonneg_left (by norm_num) h₄ (by linarith only [hu,hb])
  rw [ask,hz,deep,cash]
  linarith only [hf,hd]

theorem rebate_cost (y : Vec n) (h : (∑ i, y i) ≤ 564/1000) :
    cash (∑ i, y i) * density y = (rebate n).cost y := by
  rw [(exact_fee h).2]
  simp only [rebate,Fee.net,Fee.combine,Fee.first,Fee.second]
  ring

def Strong (z : Zone) : Prop :=
  ∀ {m : ℝ} {ys : List ℝ}, Region z m ys → m + ys.sum ≤ 564/1000

theorem strong_upper : Strong upperFour := by
  intro m ys r
  have hl : ys.length = 4 := r.length
  have hd := r.square
  rw [hl] at hd
  have hh : HighFour id ys m := r.mark
  linarith only [hd,hh.2]

theorem strong_broad (i : Fin 8) : Strong (broadSix i) := by
  intro m ys r
  have hl : ys.length = 6 := r.length
  have hd := r.square
  rw [hl] at hd
  obtain ⟨ho,_,_,_,hc⟩ := r.mark
  linarith only [hd,broad_floor r.data hc r.upper ho]

theorem price_deep {P : Set (Vec (n+1))} (hn : n ≤ 6) (hd : z.depth = deep)
    (hs : Strong z) (hc : Contains z P) : Priced z (rebate (n+1)) P := by
  intro j hj x hr _ y hy hw ho
  obtain ⟨hp,hb⟩ := mark_valid hj hr hy hw
  obtain ⟨hl,hg⟩ := mark_distance hn hy hw
  have hu := hs hr
  rw [List.sum_ofFn] at hu
  refine ⟨hc j hj x hr y hy hw ho,?_⟩
  rw [← rebate_cost _ (hl.trans hu)]
  have hn' : 0 ≤ ∑ i, y i := sum_nonneg fun i _ => (hp i).le
  exact cost_with_density (cash_bound hn' hl hg hu hd) (exact_fee (hl.trans hu)).1 hp hb

end WangS3.Slices
end

end
