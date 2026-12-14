import Conjectures.Erdos.P708.Part028

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- MomentCutoff.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Double.Problem Erdos708.Elementary
noncomputable section
variable {L : ℝ → ℝ} {E : ℕ → ℝ} {κ : ℝ} {x : Grid} {N p : ℕ} {g f : ℝ → ℝ}
theorem grid_long (D : LogRules L) (I : Counts L E)
    (X : Interpreted L x) (h3 : 3 ≤ x.p) (hlog : val (loLog x.p) ≤ L x.p)
    (g : longGrid x = true) (hw : x.p^3 ≤ N) (z : ℤ) :
    (twoLarge x.p N).card ≤ (survivors x.p N z).card := by
  simp only [longGrid,Bool.and_eq_true,decide_eq_true_eq] at g
  have hp : 1 < (x.p:ℝ) := by exact_mod_cast (show 1 < x.p by omega)
  have hlow : 3 * L x.p ≤ L N := by
    rw [← D.cube (by linarith)]
    exact D.mono (by positivity) (by exact_mod_cast hw)
  have hl : 0 < L N := by linarith [D.pos _ hp]
  have hN : 0 < N := lt_of_lt_of_le (pow_pos (by omega) 3) hw
  apply signed_gap hN z hl (I.long D h3 hw)
  rcases le_or_gt 192 (4*L N) with h|h
  · exact table_tail_bound X h hN g.1
  let j := ⌊4*L N⌋₊
  have hl' : (j:ℝ) ≤ 4*L N := Nat.floor_le (by positivity)
  have hu' : 4*L N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 192 := by exact_mod_cast hl'.trans_lt h
  have hb : 12*loLog x.p / S ≤ j := by
    apply floor_lower _ hu'
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hlog
    linarith only [hlog,hlow]
  exact table_cell_bound X hj.le hl' hu' hN
    (of_decide_eq_true (span_at g.2 j hb (by omega)))
theorem grid_short (D : LogRules L) (I : Counts L E)
    (X : Interpreted L x) (hp : x.p.Prime) (h3 : 3 ≤ x.p) (h6 : x.p ≤ 600)
    (HL : TableLogs L) (g : altGrid x = true)
    (hw : x.p^2 < N) (hw' : N < x.p^3) (z : ℤ) :
    (twoLarge x.p N).card ≤ (survivors x.p N z).card := by
  apply le_trans (Finset.card_le_card (short_subset hw'.le))
  rcases eq_or_ne x.p 3 with he|he
  · rw [he] at hw' ⊢
    rw [no_pair_three hw'.le,Finset.card_empty]
    exact Nat.zero_le _
  have h5 : 5 ≤ x.p := by
    have hn : x.p ≠ 4 := by intro he'; rw [he'] at hp; exact (by decide : ¬Nat.Prime 4) hp
    omega
  have hp1 : (1:ℝ)<x.p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<x.p := by linarith
  have hN : 0 < N := by omega
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hl := D.mono (show (0:ℝ)<(x.p:ℝ)^2 by positivity)
    (by exact_mod_cast hw.le : (x.p:ℝ)^2 ≤ N)
  rw [sq,D.mul hp0 hp0] at hl
  have hu : L N < 3*L x.p := by
    rw [← D.cube hp0,←not_le,D.compare (by positivity) hN']
    exact not_le_of_gt (by exact_mod_cast hw')
  have hL : 0 < L N := by linarith [D.pos _ hp1]
  obtain ⟨hlp,hup⟩ := HL _ hp h3 h6
  let j := ⌊4*L N⌋₊
  have hj : (j:ℝ) ≤ 4*L N := Nat.floor_le (by positivity)
  have hj' : 4*L N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hja : 8*loLog x.p / S ≤ j := by
    apply floor_lower _ hj'
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hlp
    linarith
  have hjb : j < up (12*hiLog x.p) S := by
    apply upper_jump _ hj
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hup
    linarith
  simp only [altGrid,ite_eq_right he,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨ha,_,hb⟩,hc⟩ := g
  obtain ⟨hf,hs,hs',hu'⟩ := of_decide_eq_true (span_at hc _ hja hjb)
  have hcost := I.alt_cost_bound D hp h5 h6 hw hw' hj hj' (ha.trans_le hja) hs hs' HL
  apply signed_gain hN z hL hcost
  apply le_trans (short_round hf hu')
  have h₀ := (X.env.cells j (hjb.le.trans hb) z N hN' (by simpa using hj)).1
  exact mul_le_mul (by linarith only [hj]) (sub_le_sub X.lo h₀)
    (sub_nonneg.mpr (val_mono hf)) hL.le
theorem small_cutoff (D : LogRules L) (I : Counts L E) (HL : TableLogs L)
    (hp : p.Prime) (h6 : p ≤ 600) (hw : p^2 < N) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  rcases hp.two_le.eq_or_lt with he|h3
  · subst p; exact two_survivors N z
  obtain ⟨i,hi,he⟩ := table_cover hp h3 h6
  subst p
  have X := interpreted_table D HL (show i+1 ≤ 108 by omega)
  have hg := gridStep_pass i (Nat.zero_le _) hi
  simp only [gridStep,Bool.and_eq_true] at hg
  rcases lt_or_ge N ((table (i+1)).p^3) with h|h
  · exact grid_short D I X hp h3 h6 HL (altGrid_pass hi) hw h z
  · exact grid_long D I X h3 (HL _ hp h3 h6).1 hg.1.2 h z
theorem large_cutoff (S : LogRules L) (I : Counts L E)
    (D : Delay g f) (term : Terminal g f correction κ)
    {K e : ℝ} (hk : 0 ≤ K) (hκ : 0 < κ)
    (r : Endpoint (density p/κ) (L p) e) (he' : e ≤ E p)
    (B : CorrectBound g f (fun T ↦ L T + 1/2) K (density p/κ) (error (density p) p))
    (hp : p.Prime) (hg : 600 < p) (hw : p^2 < N) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlp : (p:ℝ)^2 ≤ N := by exact_mod_cast hw.le
  have hv : 2*L p ≤ L N := by
    have hm := S.mono (by positivity) hlp
    rw [sq,S.mul hp0 hp0] at hm
    linarith
  have hl : 0 < L N := by linarith [r.large]
  have he := error_int hκ p N 1
  rw [Int.cast_one] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine B.compare D term r hk hN hv rfl (error_int hκ _ _ z) he ?_ ?_
  · intro hq
    have hc : N ≤ p^3 := by
      rw [← S.cube hp0,S.compare hN (by positivity)] at hq
      exact_mod_cast hq
    have hlp' : 0 < L p := by linarith only [r.large]
    apply le_trans _ ((I.cubic S (by omega : 41 ≤ p) hw hc).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (div_le_div_of_nonneg_right (sub_le_sub_left he' _) hlp'.le) _) (by norm_num)))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (short_subset hc))) hN.le) hl.le
  · intro hq
    have hc : p^3 ≤ N := by
      rw [← S.cube hp0,S.compare (by positivity) hN] at hq
      exact_mod_cast hq
    apply (I.long S (by omega : 3 ≤ p) hc).trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_sub_iff_add_le.mpr
    rw [add_comm,←Nat.cast_add]
    exact Nat.cast_le.mpr (positive_supply p N)
end
end Erdos708.ProductClock.Moment
end

-- ClockGradient.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
theorem grid_mono {m n : ℕ} (h : m ≤ n) : grid m ≤ grid n := by
  unfold grid
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
theorem grid_prev {n : ℕ} (h : 400 ≤ n) : grid n - 1 = grid (n-400) := by
  unfold grid
  rw [Nat.cast_sub h]
  norm_num
  ring
theorem grid_grad_data {a b c d n : ℕ} {g f : ℝ}
    (hn : 0 < n)
    (h1 : (a:ℝ) ≤ S*g ∧ S*g ≤ b) (h2 : (c:ℝ) ≤ S*f ∧ S*f ≤ d) :
    ((↑(G*(a+c)/n:ℕ)):ℝ) ≤ S*((g+f)/grid n) ∧
      S*((g+f)/grid n) ≤ up (G*(b+d)) n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : S*((g+f)/grid n) = (400*(S*g+S*f))/(n:ℝ) := by
    unfold grid
    ring
  rw [he]
  constructor
  · apply (round_down _ _ hn).trans
    push_cast
    apply div_le_div_of_nonneg_right _ hn'.le
    have hG : (G:ℝ) = 400 := by norm_num [G]
    rw [hG]
    linarith only [h1.1,h2.1]
  · apply le_trans _ (round_up _ _ hn)
    push_cast
    apply div_le_div_of_nonneg_right _ hn'.le
    have hG : (G:ℝ) = 400 := by norm_num [G]
    rw [hG]
    linarith only [h1.2,h2.2]
theorem gradient {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {n : ℕ} (hn : start i ≤ n) (hn' : n ≤ 3600) :
    (grad i n Nat.div D0 A0 : ℝ) ≤ S*slope g f i (grid n) ∧
      S*slope g f i (grid n) ≤ (grad i n up D1 A1 : ℝ) := by
  have h0 := grid_mono hn
  rw [start_eq] at h0
  rw [slope_eq h0]
  cases i
  · change 800 ≤ n at hn
    have h1 := grid_grad_data (n := n) (by omega) (B.minus _ hn')
      (B.plus (n-400) (by omega) (by omega))
    rw [grid_prev (by omega : 400 ≤ n)]
    simp only [grad,Bool.not_false,Bool.true_and,Bool.false_and,decide_eq_true_eq,not_lt_of_ge hn,ite_false,Bool.false_eq_true]
    exact h1
  · change 380 ≤ n at hn
    by_cases hl : n ≤ 1200
    · have hl' : grid n ≤ 3 := by
        have hq := grid_mono hl
        norm_num [grid] at hq ⊢
        exact hq
      have h2 := P.first _ h0 hl'
      change (grad true n Nat.div D0 A0 : ℝ) ≤ S*((f (grid n) + g (grid n-1))/grid n) ∧
        S*((f (grid n) + g (grid n-1))/grid n) ≤ (grad true n up D1 A1 : ℝ)
      rw [h2]
      have he : (S:ℝ)*((2/grid n)/grid n) =
          (↑(2*S*G*G:ℕ):ℝ)/(↑(n*n:ℕ):ℝ) := by
        unfold grid G
        push_cast
        ring
      rw [he]
      have hnn : 0 < n*n := Nat.mul_pos (by omega) (by omega)
      simp only [grad,Bool.not_true,Bool.true_and,Bool.false_and,decide_eq_true_eq,hl,ite_false,ite_true,Bool.false_eq_true]
      exact ⟨round_down (2*S*G*G) _ hnn,round_up (2*S*G*G) _ hnn⟩
    · have h1 := grid_grad_data (n := n) (by omega) (B.plus n hn hn')
        (B.minus (n-400) (by omega))
      rw [grid_prev (by omega : 400 ≤ n)]
      simp only [grad,Bool.not_true,Bool.true_and,Bool.false_and,decide_eq_true_eq,hl,ite_false,ite_true,Bool.false_eq_true]
      exact h1
end
end Erdos708.ProductClock
end

-- ClockTerminalCells.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shortCell (n : Nat) : Bool :=
  let top := if n < 1200 then 138 * (n+1-800)
    else 138 * 400 + 90 * (n+1-1200)
  decide (100*n*D1 n + S*top ≤ 100*n*kl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem terminal_pass : span 804 1321 shortCell = true ∧
    1000*3*(D1 1200 + A1 1200) ≤ 615*S ∧ 100*kh ≤ 57*S := by
  decide +kernel
end Erdos708.Slim
end

-- ClockTerminalBase.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim Set
noncomputable section
namespace Delay
variable {g f : ℝ → ℝ} {t : ℝ}
theorem weighted (P : Delay g f) (i : Bool) (ht : 3 ≤ t) :
    t*level g f i t ≤ 3*level g f i 3 := by
  have he : leftEnd i ≤ 3 := by cases i <;> norm_num [leftEnd]
  apply descent (F := fun x ↦ x*level g f i x) ht
  · intro x hx
    have h1 := P.pos (he.trans hx.1)
    refine ⟨level g f i x,h1,?_⟩
    intro y hy
    have h2 := P.mono (he.trans hy.1) hy.2
    have hy0 : 0 ≤ y := by linarith only [hy.1]
    linarith only [mul_le_mul_of_nonneg_left h2 hy0]
  · intro x hx
    have h0 : 0 < x := by linarith only [hx.1]
    have h1 := he.trans hx.1
    have h2 := P.opp_pos (i := i) (t := x-1) (by linarith only [h1])
    have h3 : 0 < slope g f i x - level g f i x/x := by
      rw [slope_eq h1,←sub_div]
      exact div_pos (by linarith only [h2]) h0
    obtain ⟨δ,hδ,hg⟩ := P.right i x h1 _ h3
    obtain ⟨y,hl,hu⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hδ))
    obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu
    refine ⟨y,⟨hl,hu1.le⟩,?_⟩
    have h4 := hg y ⟨hl,hu2⟩
    rw [sub_sub_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    rw [←mul_assoc, mul_div_cancel₀ _ h0.ne'] at h5
    linarith only [h5,mul_le_mul_of_nonneg_left (P.mono h1 hl.le) (sub_nonneg.mpr hl.le)]
theorem three (P : Delay g f) (B : GridBounds g f) (ht : 3 ≤ t) :
    t*(g t+f t) ≤ 615/1000 := by
  have h1 := P.weighted false ht
  have h2 := P.weighted true ht
  have he : (1200:ℝ)/400 = 3 := by norm_num
  have hg : (S:ℝ)*g 3 ≤ D1 1200 := by
    simpa only [Nat.cast_ofNat,he] using (B.minus 1200 (by decide)).2
  have hf : (S:ℝ)*f 3 ≤ A1 1200 := by
    simpa only [Nat.cast_ofNat,he] using (B.plus 1200 (by decide) (by decide)).2
  have hz : (1000:ℝ)*3*((D1 1200:ℝ)+A1 1200) ≤ 615*S := by
    exact_mod_cast terminal_pass.2.1
  have h3 : 3*(g 3+f 3) ≤ 615/1000 := by
    apply le_of_mul_le_mul_left _ Spos
    linarith only [hz,hg,hf]
  change t*g t ≤ 3*g 3 at h1
  change t*f t ≤ 3*f 3 at h2
  linarith only [h1,h2,h3]
theorem two_slope (P : Delay g f) (hk : g 2 ≤ 57/100) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 69/100 < slope g f false t := by
  have ht0 : 0 < t := by linarith
  rw [slope_eq (i := false) ht]
  apply (lt_div_iff₀ ht0).mpr
  change 69/100*t < g t + f (t-1)
  have h1 := P.first (t-1) (by linarith) (by linarith)
  rw [P.cap _ (by linarith)] at h1
  have h2 : 198/100 ≤ 2/(t-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  linarith only [hk,h1,h2,ht',P.lower_pos t]
theorem two_band (P : Delay g f) (hk : g 2 ≤ 57/100) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 138/100*(t-2) ≤ t*(g 2-g t) := by
  have h1 : g t+69/100*t ≤ g 2 + 69/100*2 := by
    apply descent (F := fun u ↦ g u+69/100*u) ht
    · intro x hx
      refine ⟨69/100,by norm_num,?_⟩
      intro y hy
      linarith only [P.lower_mono _ _ hy.2]
    · intro x hx
      have h2 := P.two_slope hk hx.1 (hx.2.le.trans ht')
      obtain ⟨δ,hδ,hg⟩ := P.right false x hx.1 _ (sub_pos.mpr h2)
      obtain ⟨y,hl,hu⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hδ))
      obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu
      refine ⟨y,⟨hl,hu1.le⟩,?_⟩
      have h3 := hg y ⟨hl,hu2⟩
      rw [sub_sub_cancel] at h3
      change 69/100*(y-x) ≤ g x-g y at h3
      linarith only [h3]
  linarith only [h1,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (P.lower_mono _ _ ht))]
end Delay
end
end Erdos708.ProductClock
end

-- ClockTerminal.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
namespace Delay
variable {g f : ℝ → ℝ} {t z y : ℝ}
theorem low_corner (B : GridBounds g f) {n : ℕ} (hn : 804 ≤ n) (hn' : n < 1321)
    (hk : (kl:ℝ) ≤ S*g 2) (hz : z ≤ 1) (hy : 0 ≤ y)
    (ht : 2+(z+y) ≤ grid (n+1)) :
    138/100*z+9/10*y ≤ grid n * (g 2-g (grid n)) := by
  have h0 := span_elim terminal_pass.1 hn hn'
  unfold shortCell at h0
  dsimp only at h0
  have h1 : 100*n*D1 n + S*(if n < 1200 then 138*(n+1-800)
      else 138*400+90*(n+1-1200)) ≤ 100*n*kl := of_decide_eq_true h0
  have hg : (S:ℝ)*g (grid n) ≤ D1 n := (B.minus _ (by omega)).2
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hg hn0
  have h3 := mul_le_mul_of_nonneg_left hk hn0
  unfold grid at ht
  push_cast at ht
  have h4 := mul_le_mul_of_nonneg_left ht Spos.le
  apply le_of_mul_le_mul_left _ Spos
  rw [show grid n * (g 2-g (grid n)) =
      (n:ℝ)/400 * (g 2-g (grid n)) from rfl]
  split at h1
  · have hcast := (show
        ((↑(100*n*D1 n + S*(138*(n+1-800)):ℕ)):ℝ) ≤ (↑(100*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_mul 138,
      Nat.cast_sub (by omega : 800 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_nonneg Spos.le hy]
  · have hcast := (show
        ((↑(100*n*D1 n + S*(138*400+90*(n+1-1200)):ℕ)):ℝ) ≤ (↑(100*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_add,Nat.cast_mul 90,
      Nat.cast_sub (by omega : 1200 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_le_mul_of_nonneg_left hz Spos.le]
theorem compact_terminal (P : Delay g f) (B : GridBounds g f)
    (hk : (kl:ℝ) ≤ S*g 2) (hk' : S*g 2 ≤ kh) :
    Compact.Terminal g f correction (g 2) where
  hcap := fun t ↦ ⟨(correction_pos t).le,correction_bound t⟩
  long := fun t h ↦ ⟨P.three B h,correction_moment t⟩
  short := by
    intro t z y hz hz' hy _ ht ht'
    have ht0 : 2 ≤ t := by linarith
    rcases le_or_gt t (201/100) with hs | hs
    · have h57 : g 2 ≤ 57/100 := by
        have hh : 100*(kh:ℝ) ≤ 57*S := by exact_mod_cast terminal_pass.2.2
        apply le_of_mul_le_mul_left _ Spos
        linarith only [hh,hk']
      linarith only [P.two_band h57 ht0 hs,ht,hy]
    obtain ⟨n,hn,_,hl,hu⟩ := locate
      (show grid 804 ≤ t by norm_num [grid]; linarith) (show t < 9 by linarith)
    have hn' : n < 1321 := by
      by_contra! h
      have h1 : 33/10 < grid n :=
        lt_of_lt_of_le (show 33/10 < grid 1321 by norm_num [grid]) (grid_mono h)
      linarith
    have h2 : 2 ≤ grid n :=
      (show (2:ℝ) ≤ grid 804 by norm_num [grid]).trans (grid_mono hn)
    exact (low_corner B hn hn' hk hz' hy (ht.trans hu.le)).trans
      (mul_le_mul hl (sub_le_sub_left (P.lower_mono _ _ hl) _)
        (sub_nonneg.mpr (P.lower_mono _ _ h2)) (by linarith))
end Delay
end
end Erdos708.ProductClock
end

-- MomentPayCells.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def payCell (n : Nat) : Bool :=
  let top := if n < 940 then 1470*(n+1-800) else 1225*(n+1-800)+31500
  decide (1000*n*D1 n + S*top ≤ 1000*n*kl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pay_pass : span 804 1241 payCell = true := by decide +kernel
end Erdos708.Slim
end

-- MomentPayBand.lean
section
namespace Erdos708.ProductClock.Delay
open Erdos708.Slim
variable {g f : ℝ → ℝ} {t z y : ℝ}
theorem near_slope (P : Delay g f) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 735/1000 < slope g f false t := by
  have ht0 : 0 < t := by linarith
  rw [slope_eq (i := false) ht]
  apply (lt_div_iff₀ ht0).mpr
  change 735/1000*t < g t + f (t-1)
  have h1 := P.first (t-1) (by linarith) (by linarith)
  rw [P.cap _ (by linarith)] at h1
  have h2 : 198/100 ≤ 2/(t-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h3 := P.support false 2 t le_rfl ht
  rw [P.slope_top] at h3
  change g 2 ≤ g t + (t-2)*1 at h3
  linarith only [h1,h2,ht',h3]
theorem near_band (P : Delay g f) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 147/100*(t-2) ≤ t*(g 2-g t) := by
  have h1 : g t+735/1000*t ≤ g 2 + 735/1000*2 := by
    apply descent (F := fun u ↦ g u+735/1000*u) ht
    · intro x hx
      refine ⟨735/1000,by norm_num,?_⟩
      intro y hy
      linarith only [P.lower_mono _ _ hy.2]
    · intro x hx
      have h2 := P.near_slope hx.1 (hx.2.le.trans ht')
      obtain ⟨δ,hδ,hg⟩ := P.right false x hx.1 _ (sub_pos.mpr h2)
      obtain ⟨y,hl,hu⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hδ))
      obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu
      refine ⟨y,⟨hl,hu1.le⟩,?_⟩
      have h3 := hg y ⟨hl,hu2⟩
      rw [sub_sub_cancel] at h3
      change 735/1000*(y-x) ≤ g x-g y at h3
      linarith only [h3]
  linarith only [h1,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (P.lower_mono _ _ ht))]
theorem pay_corner (B : GridBounds g f) {n : ℕ} (hn : 804 ≤ n) (hn' : n < 1241)
    (hk : (kl:ℝ) ≤ S*g 2) (hy : 0 ≤ y) (hy' : y ≤ 1/10)
    (ht : 2+(z+y) ≤ grid (n+1)) :
    294/100*(z/2-z^2/12)+14/10*y ≤ grid n * (g 2-g (grid n)) := by
  have h0 := span_elim pay_pass hn hn'
  unfold payCell at h0
  dsimp only at h0
  have h1 : 1000*n*D1 n + S*(if n < 940 then 1470*(n+1-800)
      else 1225*(n+1-800)+31500) ≤ 1000*n*kl := of_decide_eq_true h0
  have hg : (S:ℝ)*g (grid n) ≤ D1 n := (B.minus _ (by omega)).2
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hg hn0
  have h3 := mul_le_mul_of_nonneg_left hk hn0
  unfold grid at ht
  push_cast at ht
  have h4 := mul_le_mul_of_nonneg_left ht Spos.le
  apply le_of_mul_le_mul_left _ Spos
  rw [show grid n * (g 2-g (grid n)) =
      (n:ℝ)/400 * (g 2-g (grid n)) from rfl]
  split at h1
  · have hcast := (show
        ((↑(1000*n*D1 n + S*(1470*(n+1-800)):ℕ)):ℝ) ≤ (↑(1000*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_mul 1470,
      Nat.cast_sub (by omega : 800 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_nonneg Spos.le hy,mul_nonneg Spos.le (sq_nonneg z)]
  · have hcast := (show
        ((↑(1000*n*D1 n + S*(1225*(n+1-800)+31500):ℕ)):ℝ) ≤ (↑(1000*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_add,Nat.cast_mul 1225,
      Nat.cast_sub (by omega : 800 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_le_mul_of_nonneg_left hy' Spos.le,
      mul_nonneg Spos.le (sq_nonneg (z-1/2))]
end Erdos708.ProductClock.Delay
end

-- MomentPayment.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
variable {g f : ℝ → ℝ}
theorem short_supply (P : Delay g f) (B : GridBounds g f)
    (hk : (kl:ℝ) ≤ S*g 2) (t z b : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1/10) (ht : 2+(z+b) ≤ t) :
    294/100*(z/2-z^2/12)+14/10*b ≤ t*(g 2-g t) := by
  let u := 2+(z+b)
  have hu0 : 2 ≤ u := by unfold u; linarith
  have hu1 : u ≤ 31/10 := by unfold u; linarith
  have ht0 : 0 ≤ t := by linarith
  have hmove {x : ℝ} (hx : 2 ≤ x) (hxt : x ≤ t) : x*(g 2-g x) ≤ t*(g 2-g t) :=
    mul_le_mul hxt (sub_le_sub_left (P.lower_mono _ _ hxt) _)
      (sub_nonneg.mpr (P.lower_mono _ _ hx)) ht0
  rcases le_or_gt u (201/100) with hs|hs
  · apply le_trans _ (hmove hu0 ht)
    have h := P.near_band hu0 hs
    unfold u at h ⊢
    linarith only [h,hb,sq_nonneg z]
  obtain ⟨n,hn,_,hl,hu⟩ := locate
    (show grid 804 ≤ u by norm_num [grid]; linarith) (show u < 9 by linarith)
  have hn' : n < 1241 := by
    by_contra! h
    have h1 : 31/10 < grid n :=
      lt_of_lt_of_le (show 31/10 < grid 1241 by norm_num [grid]) (grid_mono h)
    linarith
  have h2 : 2 ≤ grid n :=
    (show (2:ℝ) ≤ grid 804 by norm_num [grid]).trans (grid_mono hn)
  exact (Delay.pay_corner B hn hn' hk hb hb' hu.le).trans (hmove h2 (hl.trans ht))
theorem payment (P : Delay g f) (B : GridBounds g f) (hk : (kl:ℝ) ≤ S*g 2) :
    Terminal g f correction (g 2) where
  short := short_supply P B hk
  long := fun t ht ↦ ⟨P.three B ht,correction_moment t⟩
  hcap := fun t ↦ ⟨(correction_pos t).le,correction_bound t⟩
end Erdos708.ProductClock.Moment
end

-- MomentTransfer.lean
section
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
namespace Step
variable {K q a b p x w : ℝ} {g f : ℝ → ℝ}
theorem propagate (H : Step K q a b p x) (P : Delay g f)
    (U : ∀ i t, leftEnd i ≤ t → Controls g f i t) :
    transfer g f K (line K q b a) a b p x := by
  intro i w ht
  let C := slot g f (!i) K (w-x) b / b
  let F := fun z ↦ bound g f i (line K q b z) w z + z*C
  have ha := (H.args a ⟨le_rfl,H.order⟩).pos
  have hb := ha.trans_le H.order
  have htz (z : ℝ) (hz : a ≤ z) : leftEnd i ≤ phase w z :=
    ht.trans (phase_mono ha ((left_pos i).trans_le ht) hz)
  have h1 : F b ≤ F a := by
    apply descent H.order
    · intro z hz
      let v := level g f i (phase w z) + 3*z^2 * correction (phase w z)
           + 3*|q| * z + z^3 * line K q b z * 10*(w+12*z)
      refine ⟨|v+C|+1,by positivity,?_⟩
      intro y hy
      have h2 := left_bound P (ha.trans_le hy.1) hy.2 (htz y hy.1) (H.range z hz).1
      change bound g f i (line K q b z) w z - bound g f i (line K q b y) w y ≤
        (z-y)*v at h2
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (v+C)) (sub_nonneg.mpr hy.2)
      unfold F
      linarith only [h2,h3,hy.2]
    · intro z hz
      have h2 := htz z hz.1
      have h3 := H.increase P ⟨hz.1,hz.2.le⟩ h2 (U i _ h2)
      have hj := (bound_jet P K q b (ha.trans_le hz.1) h2).add
        ((Jet.identity z).mul (Jet.constant z C))
      apply hj.decreases _ hz.2
      unfold C
      linarith only [h3]
  unfold F at h1
  have he : line K q b b = K := by simp [line]
  rw [he] at h1
  have hstep := H.args b ⟨H.order,le_rfl⟩
  have hp : 0 < p := by linarith [hstep.large]
  have h2 : b*C - a*C = slot g f (!i) K (w-x) b / p := by
    unfold C
    rw [hstep.clock]
    field_simp
    ring
  linarith only [h1,h2]
end Step
end
end Erdos708.ProductClock.Moment
end

-- MomentGrid.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def floorSlope (i : Bool) (a b : Nat) : Nat :=
  if !i ∧ a < 800 then 0 else grad i b Nat.div D0 A0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ceilSlope (i : Bool) (a b : Nat) : Nat :=
  if !i ∧ b < 800 then 0 else
  if !i ∧ a < 800 then S else grad i a up D1 A1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leftEdge (i : Bool) (a : Nat) : Nat := if i then a else max 800 a
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ceilCurve (i : Bool) (a b : Nat) : Nat :=
  let v := leftEdge i a
  if !i ∧ b < 800 then 0 else
    up ((2*ceilSlope i v b + ceilSlope (!i) (v-400) (b-400))*400) v
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def saved (i : Bool) (n : Nat) : Nat :=
  if 1210 ≤ n then floorSlope i (n-810) (n+11-800) else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cold (i : Bool) (n : Nat) :=
  ceilCurve (!i) (n-410) (n+11-400)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def excess (i : Bool) (n : Nat) : Nat :=
  up ((n+65)*ceilCurve (!i) (n-400) (n+1-400)) 400 -
    3*floorSlope (!i) (n-400) (n+1-400) - saved i n
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cost (i : Bool) (n : Nat) : Nat :=
  up (8*ceilSlope (!i) (n-400) (n+1-400)) 100 +
    up (128*cold i n) 10000 + up (1004*hu (n-410)) 1000 +
    up (11*saved i n) 100000 + up (9*excess i n) 100
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def valid (i : Bool) (n : Nat) : Bool :=
  if n < 1280 then decide (cost i n + 3*hu n < 6*grad i (n+1) Nat.div D0 A0)
  else decide (cost i n < 6*grad i (n+1) Nat.div D0 A0 + 5*hd (n+1))
end Erdos708.ProductClock.Moment
end

-- MomentWindow.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
structure Window (i : Bool) (a b : ℕ) (t : ℝ) : Prop where
  base : i = true → 380 ≤ a
  left : a = 0 ∨ grid a ≤ t
  right : t ≤ grid b
  cap : b ≤ 3600
variable {g f : ℝ → ℝ} {i : Bool} {a b : ℕ} {t : ℝ}
theorem Window.edge (W : Window i a b t) (ht : leftEnd i ≤ t) :
    start i ≤ leftEdge i a ∧ grid (leftEdge i a) ≤ t ∧ leftEdge i a ≤ b := by
  have hl : start i ≤ leftEdge i a := by
    cases i
    · exact le_max_left _ _
    · exact W.base rfl
  have hm : grid (leftEdge i a) ≤ t := by
    rcases W.left with hx|hx
    · cases i
      · rw [hx]
        exact (show grid (leftEdge false 0) = leftEnd false by norm_num [grid,leftEdge,leftEnd]).le.trans ht
      · have := W.base rfl
        omega
    · cases i
      · have h2 : grid 800 ≤ t := (start_eq false).le.trans ht
        unfold leftEdge
        simp only [Bool.false_eq_true,ite_false]
        rcases le_total 800 a with hl|hl
        · rw [max_eq_right hl]
          exact hx
        · rw [max_eq_left hl]
          exact h2
      · exact hx
  refine ⟨hl,hm,?_⟩
  have hh := hm.trans W.right
  unfold grid at hh
  exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<400)).mp hh
theorem Window.shift (W : Window i a b t) (ht : leftEnd i ≤ t) :
    Window (!i) (leftEdge i a-400) (b-400) (t-1) := by
  obtain ⟨hl,hm,hb⟩ := W.edge ht
  refine ⟨?_,?_,?_,by have := W.cap; omega⟩
  · cases i
    · change 800 ≤ leftEdge false a at hl
      intro; omega
    · simp
  · rcases le_or_gt (leftEdge i a) 400 with h|h
    · exact Or.inl (by omega)
    · right
      rw [←grid_prev h.le]
      linarith only [hm]
  by_cases h : 400 ≤ b
  · rw [←grid_prev h]
    linarith only [W.right]
  · have hs := W.right
    unfold grid at *
    have h' : (b:ℝ) ≤ 400 := by exact_mod_cast (by omega : b ≤ 400)
    rw [Nat.sub_eq_zero_of_le (by omega : b ≤ 400),Nat.cast_zero]
    linarith only [h',hs]
theorem Window.magnitude (W : Window i a b t) (P : Delay g f) (B : GridBounds g f) :
    (floorSlope i a b : ℝ) ≤ S*slope g f i t ∧
    S*slope g f i t ≤ (ceilSlope i a b : ℝ) := by
  by_cases ht : leftEnd i ≤ t
  · obtain ⟨hl,hm,hb⟩ := W.edge ht
    have h₁ := (gradient P B (hl.trans hb) W.cap).1.trans
      (mul_le_mul_of_nonneg_left (P.slope_mono ht W.right) Spos.le)
    have h₂ := (mul_le_mul_of_nonneg_left (P.slope_mono
      ((start_eq i).symm.le.trans (grid_mono hl)) hm) Spos.le).trans
      (gradient P B hl (hb.trans W.cap)).2
    cases i
    · change 800 ≤ leftEdge false a at hl
      have hn : ¬b < 800 := not_lt_of_ge (hl.trans hb)
      by_cases ha : a < 800
      · simp only [floorSlope,ceilSlope,Bool.not_false,true_and,ha,hn,ite_true,ite_false,Nat.cast_zero]
        have hup := P.slope_mono (show leftEnd false ≤ (2:ℝ) from le_rfl)
          (show 2 ≤ t from ht)
        rw [P.slope_top] at hup
        exact ⟨mul_nonneg Spos.le (P.slope_pos ht).le,
          (mul_le_mul_of_nonneg_left hup Spos.le).trans_eq (mul_one _)⟩
      · simp only [floorSlope,ceilSlope,Bool.not_false,true_and,ha,hn,ite_false]
        have he : leftEdge false a = a := max_eq_right (le_of_not_gt ha)
        rw [he] at h₂
        exact ⟨h₁,h₂⟩
    · exact ⟨h₁,h₂⟩
  cases i
  · have ht' : t < 2 := lt_of_not_ge ht
    have ha : a < 800 := by
      rcases W.left with h|h
      · omega
      · exact lt_of_not_ge (fun ha ↦ ht (((start_eq false).symm.le.trans (grid_mono ha)).trans h))
    simp [floorSlope,ha,slope,ht']
  · have ha := W.base rfl
    rcases W.left with h|h
    · omega
    · exact (ht (((start_eq true).symm.le.trans (grid_mono ha)).trans h)).elim
end
end Erdos708.ProductClock.Moment
end

-- MomentCurve.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {a b : ℕ} {t : ℝ}
theorem Window.curve (W : Window i a b t) (P : Delay g f) (B : GridBounds g f) :
    S * curvature g f i t ≤ (ceilCurve i a b : ℝ) := by
  by_cases ht : leftEnd i ≤ t
  · obtain ⟨hl,hm,hb⟩ := W.edge ht
    have hn : ¬((!i) = true ∧ b < 800) := by
      cases i
      · change 800 ≤ leftEdge false a at hl
        intro h; exact h.2.not_ge (hl.trans hb)
      · simp
    have hn' : ¬((!i) = true ∧ t < 2) := by
      cases i
      · change 2 ≤ t at ht
        simp [not_lt_of_ge ht]
      · simp
    let v := leftEdge i a
    have hv : 0 < v := by
      have ha : 0 < start i := by cases i <;> decide
      exact ha.trans_le hl
    have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
    have hA : Window i v b t := ⟨by cases i; simp; exact fun _ ↦ hl, Or.inr hm,W.right,W.cap⟩
    have hm1 := (hA.magnitude P B).2
    have hm2 := ((W.shift ht).magnitude P B).2
    have ht' := (left_pos i).trans_le ht
    simp only [curvature,hn',ite_false,ceilCurve,hn]
    apply le_trans _ (round_up _ _ hv)
    push_cast
    rw [←mul_div_assoc]
    apply le_trans (div_le_div_of_nonneg_right
      (by linarith only [hm1,hm2] :
        (S:ℝ)*(2*slope g f i t+slope g f (!i) (t-1)) ≤
        2*(ceilSlope i v b:ℝ)+ceilSlope (!i) (v-400) (b-400)) ht'.le)
    rw [show ∀ u : ℝ, u*400/v = u/grid v by
      intro u; unfold grid; rw [div_div_eq_mul_div]]
    exact div_le_div_of_nonneg_left (by positivity) (by unfold grid; positivity) hm
  cases i
  · have hl : t < 2 := lt_of_not_ge ht
    simp [curvature,hl]
  · have ha := W.base rfl
    rcases W.left with h|h
    · omega
    · exact (ht (((start_eq true).symm.le.trans (grid_mono ha)).trans h)).elim
theorem narrow_window {n : ℕ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    Window (!i) (n-400) (n+1-400) (t-1) := by
  have hh := (start_eq i).symm.le.trans ((grid_mono hn).trans ht)
  have W : Window i n (n+1) t := ⟨by cases i; simp; exact fun _ ↦ hn,Or.inr ht,ht'.le,hn'⟩
  have he : leftEdge i n = n := by
    cases i
    · exact max_eq_right hn
    · rfl
  have H := W.shift hh
  rwa [he] at H
theorem wide_window {n : ℕ} {u : ℝ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1))
    (hu : t-1-25/1000 ≤ u) (hu' : u ≤ t-1+25/1000) :
    Window (!i) (n-410) (n+11-400) u := by
  refine ⟨?_,?_,?_,by omega⟩
  · cases i
    · change 800 ≤ n at hn
      intro; omega
    · simp
  · rcases le_or_gt n 410 with h|h
    · exact Or.inl (by omega)
    · right
      unfold grid at ht ⊢
      rw [Nat.cast_sub h.le]
      push_cast
      linarith only [ht,hu]
  · unfold grid at ht' ⊢
    have hl : ((n:ℝ)+11)-400 ≤ ((n+11-400:ℕ):ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : n+11 ≤ (n+11-400)+400)
    push_cast at ht'
    linarith only [ht',hu',hl]
end
end Erdos708.ProductClock.Moment
end

-- MomentExcess.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {n : ℕ} {t : ℝ}
theorem saved_credit (P : Delay g f) (B : GridBounds g f) (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    (saved i n:ℝ)/S = 0 ∨ (t ≤ 9 ∧ 2 ≤ t-1-25/1000 ∧
      ∀ u : ℝ, t-1-25/1000 ≤ u → u ≤ t-1+25/1000 →
        (saved i n:ℝ)/S ≤ slope g f i (u-1)) := by
  by_cases h : 1210 ≤ n
  · right
    have h1 := (grid_mono h).trans ht
    have h2 := ht'.le.trans (grid_mono (show n+1 ≤ 3600 by omega))
    norm_num [grid] at h1 h2
    have h3 : 2 ≤ t-1-25/1000 := by linarith only [h1]
    refine ⟨h2,h3,?_⟩
    intro u hu hu'
    have W := wide_window hn hn' ht ht' hu hu'
    have hw : leftEnd (!i) ≤ u := le_trans (by cases i <;> norm_num [leftEnd] :
      leftEnd (!i) ≤ 2) (h3.trans hu)
    have hleft : leftEdge (!i) (n-410) = n-410 := by
      cases i
      · rfl
      · simp only [leftEdge,Bool.not_true,Bool.false_eq_true,ite_false]
        exact max_eq_right (by omega)
    have W' := W.shift hw
    rw [Bool.not_not,hleft,Nat.sub_sub,Nat.sub_sub] at W'
    rw [saved,ite_eq_left h]
    exact (div_le_iff₀ Spos).mpr ((W'.magnitude P B).1.trans_eq (mul_comm _ _))
  · left
    simp [saved,h]
private theorem cut_sub {a b c : ℕ} :
    (a:ℝ)-b-c ≤ ((a-b-c:ℕ):ℝ) := by
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (by omega : a ≤ a-b-c+c+b)
theorem excess_bound (P : Delay g f) (B : GridBounds g f) (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    S * max ((t+16/100)*curvature g f (!i) (t-1) -
      3*slope g f (!i) (t-1) - (saved i n:ℝ)/S) 0 ≤ excess i n := by
  have W := narrow_window hn hn' ht ht'
  have hc := W.curve P B
  have hl := (W.magnitude P B).1
  have hpos := (left_pos i).trans_le ((start_eq i).symm.le.trans ((grid_mono hn).trans ht))
  have hm : t+16/100 ≤ ((n:ℝ)+65)/400 := by
    unfold grid at ht'
    push_cast at ht'
    linarith
  have hv := (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ t+16/100)).trans
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  have hround := round_up ((n+65)*ceilCurve (!i) (n-400) (n+1-400)) 400 (by decide)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat] at hround
  have hu := cut_sub (a := up ((n+65)*ceilCurve (!i) (n-400) (n+1-400)) 400)
    (b := 3*floorSlope (!i) (n-400) (n+1-400)) (c := saved i n)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have hcancel := mul_div_cancel₀ (saved i n:ℝ) Spos.ne'
  rw [mul_max_of_nonneg _ _ Spos.le,mul_zero]
  refine max_le ?_ (Nat.cast_nonneg _)
  unfold excess
  linarith only [hv,hl,hround,hu,hcancel]
end
end Erdos708.ProductClock.Moment
end

-- MomentCost.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {n : ℕ} {t : ℝ}
private theorem corr (ht : grid n ≤ t) :
    S * correction (t-1-25/1000) ≤ hu (n-410) := by
  apply le_trans _ (h_grid (n-410)).2
  apply mul_le_mul_of_nonneg_left _ Spos.le
  by_cases hm : 410 ≤ n
  · apply correction_mono
    unfold grid at *
    rw [Nat.cast_sub hm]
    push_cast
    linarith only [ht]
  · rw [show n-410 = 0 by omega, correction_at (by norm_num [grid] : grid 0 ≤ 16/5)]
    exact correction_bound _
private theorem pay {x : ℝ} {a : ℕ} (b c : ℕ) (hc : 0 < c) (h : S*x ≤ a) :
    S * ((b:ℝ)/c*x) ≤ (up (b*a) c:ℝ) := by
  apply le_trans _ (round_up _ _ hc)
  rw [Nat.cast_mul]
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b)) hc'.le)
  exact le_of_eq (by ring)
private theorem pay_full (a : ℕ) : S * ((a:ℝ)/S) ≤ a :=
  (mul_div_cancel₀ _ Spos.ne').le
theorem cost_bound (P : Delay g f) (B : GridBounds g f) (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    S * (8/100*slope g f (!i) (t-1) + 128/10000*((cold i n:ℝ)/S) +
      1004/1000*correction (t-1-25/1000) + 11/100000*((saved i n:ℝ)/S) +
      9/100*max ((t+16/100)*curvature g f (!i) (t-1) -
        3*slope g f (!i) (t-1) - (saved i n:ℝ)/S) 0) ≤ (cost i n:ℝ) := by
  have h₁ := pay 8 100 (by decide) ((narrow_window hn hn' ht ht').magnitude P B).2
  have h₂ := pay 128 10000 (by decide) (pay_full (cold i n))
  have h₃ := pay 1004 1000 (by decide) (corr ht)
  have h₄ := pay 11 100000 (by decide) (pay_full (saved i n))
  have h₅ := pay 9 100 (by decide) (excess_bound P B hn hn' ht ht')
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₅
  unfold cost
  simp only [Nat.cast_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅
theorem controls_of_valid (P : Delay g f) (B : GridBounds g f)
    (hn : start i ≤ n) (hn' : n < 3600) (ht : grid n ≤ t) (ht' : t < grid (n+1))
    (h : valid i n = true) : Controls g f i t := by
  have hS := Spos
  refine ⟨(cold i n:ℝ)/S,(saved i n:ℝ)/S,by positivity,by positivity,?_,
    saved_credit P B hn hn' ht ht',?_⟩
  · intro u hl hu
    exact (le_div_iff₀ hS).mpr ((mul_comm _ _).le.trans ((wide_window hn hn' ht ht' hl hu).curve P B))
  apply lt_of_mul_lt_mul_left _ hS.le
  apply lt_of_le_of_lt (cost_bound P B hn hn' ht ht')
  have htg : leftEnd i ≤ t := (start_eq i).symm.le.trans ((grid_mono hn).trans ht)
  have hgrad := (gradient P B (i := i) (n := n+1) (by omega) (by omega)).1.trans
    (mul_le_mul_of_nonneg_left (P.slope_mono htg ht'.le) hS.le)
  unfold valid at h
  split at h
  · rename_i hn0
    have h₁ : grid (n+1) ≤ 16/5 :=
      (grid_mono (show n+1 ≤ 1280 by omega)).trans (by norm_num [grid])
    have h₂ := (mul_le_mul_of_nonneg_left (correction_mono ht) hS.le).trans (h_grid n).2
    rw [decay,ite_eq_left (ht'.trans_le h₁)]
    have h₃ : (cost i n:ℝ) + 3*(hu n:ℝ) < 6*(grad i (n+1) Nat.div D0 A0:ℝ) :=
      by exact_mod_cast (of_decide_eq_true h)
    linarith only [h₂,h₃,hgrad]
  · rename_i hn0
    have h₁ : 16/5 ≤ grid n :=
      (show (16/5:ℝ) ≤ grid 1280 by norm_num [grid]).trans (grid_mono (by omega))
    have h₂ := (h_grid (n+1)).1.trans
      (mul_le_mul_of_nonneg_left (correction_mono ht'.le) hS.le)
    rw [decay_eq (h₁.trans ht)]
    have h₃ : (cost i n:ℝ) < 6*(grad i (n+1) Nat.div D0 A0:ℝ) +
        5*(hd (n+1):ℝ) := by exact_mod_cast (of_decide_eq_true h)
    linarith only [h₂,h₃,hgrad]
end
end Erdos708.ProductClock.Moment
end

-- MomentRaw.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower800 : Segment (valid false) 800 870 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower870 : Segment (valid false) 870 940 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower940 : Segment (valid false) 940 1010 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1010 : Segment (valid false) 1010 1080 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1080 : Segment (valid false) 1080 1150 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1150 : Segment (valid false) 1150 1220 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1220 : Segment (valid false) 1220 1290 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1290 : Segment (valid false) 1290 1360 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1360 : Segment (valid false) 1360 1430 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1430 : Segment (valid false) 1430 1500 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1500 : Segment (valid false) 1500 1570 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1570 : Segment (valid false) 1570 1640 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1640 : Segment (valid false) 1640 1710 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1710 : Segment (valid false) 1710 1780 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1780 : Segment (valid false) 1780 1850 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1850 : Segment (valid false) 1850 1920 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1920 : Segment (valid false) 1920 1990 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower1990 : Segment (valid false) 1990 2060 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2060 : Segment (valid false) 2060 2130 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2130 : Segment (valid false) 2130 2200 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2200 : Segment (valid false) 2200 2270 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2270 : Segment (valid false) 2270 2340 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2340 : Segment (valid false) 2340 2410 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2410 : Segment (valid false) 2410 2480 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2480 : Segment (valid false) 2480 2550 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2550 : Segment (valid false) 2550 2620 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2620 : Segment (valid false) 2620 2690 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2690 : Segment (valid false) 2690 2760 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2760 : Segment (valid false) 2760 2830 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2830 : Segment (valid false) 2830 2900 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2900 : Segment (valid false) 2900 2970 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower2970 : Segment (valid false) 2970 3040 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3040 : Segment (valid false) 3040 3110 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3110 : Segment (valid false) 3110 3180 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3180 : Segment (valid false) 3180 3250 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3250 : Segment (valid false) 3250 3320 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3320 : Segment (valid false) 3320 3390 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3390 : Segment (valid false) 3390 3460 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3460 : Segment (valid false) 3460 3530 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lower3530 : Segment (valid false) 3530 3600 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lower_valid : Segment (valid false) 800 3600 := (segJoin (segJoin (segJoin (segJoin (segJoin lower800 lower870) (segJoin lower940 (segJoin lower1010 lower1080))) (segJoin (segJoin lower1150 lower1220) (segJoin lower1290 (segJoin lower1360 lower1430)))) (segJoin (segJoin (segJoin lower1500 lower1570) (segJoin lower1640 (segJoin lower1710 lower1780))) (segJoin (segJoin lower1850 lower1920) (segJoin lower1990 (segJoin lower2060 lower2130))))) (segJoin (segJoin (segJoin (segJoin lower2200 lower2270) (segJoin lower2340 (segJoin lower2410 lower2480))) (segJoin (segJoin lower2550 lower2620) (segJoin lower2690 (segJoin lower2760 lower2830)))) (segJoin (segJoin (segJoin lower2900 lower2970) (segJoin lower3040 (segJoin lower3110 lower3180))) (segJoin (segJoin lower3250 lower3320) (segJoin lower3390 (segJoin lower3460 lower3530))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper380 : Segment (valid true) 380 450 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper450 : Segment (valid true) 450 520 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper520 : Segment (valid true) 520 590 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper590 : Segment (valid true) 590 660 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper660 : Segment (valid true) 660 730 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper730 : Segment (valid true) 730 800 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper800 : Segment (valid true) 800 870 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper870 : Segment (valid true) 870 940 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper940 : Segment (valid true) 940 1010 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1010 : Segment (valid true) 1010 1080 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1080 : Segment (valid true) 1080 1150 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1150 : Segment (valid true) 1150 1220 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1220 : Segment (valid true) 1220 1290 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1290 : Segment (valid true) 1290 1360 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1360 : Segment (valid true) 1360 1430 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1430 : Segment (valid true) 1430 1500 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1500 : Segment (valid true) 1500 1570 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1570 : Segment (valid true) 1570 1640 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1640 : Segment (valid true) 1640 1710 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1710 : Segment (valid true) 1710 1780 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1780 : Segment (valid true) 1780 1850 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1850 : Segment (valid true) 1850 1920 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1920 : Segment (valid true) 1920 1990 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper1990 : Segment (valid true) 1990 2060 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2060 : Segment (valid true) 2060 2130 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2130 : Segment (valid true) 2130 2200 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2200 : Segment (valid true) 2200 2270 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2270 : Segment (valid true) 2270 2340 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2340 : Segment (valid true) 2340 2410 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2410 : Segment (valid true) 2410 2480 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2480 : Segment (valid true) 2480 2550 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2550 : Segment (valid true) 2550 2620 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2620 : Segment (valid true) 2620 2690 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2690 : Segment (valid true) 2690 2760 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2760 : Segment (valid true) 2760 2830 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2830 : Segment (valid true) 2830 2900 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2900 : Segment (valid true) 2900 2970 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper2970 : Segment (valid true) 2970 3040 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3040 : Segment (valid true) 3040 3110 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3110 : Segment (valid true) 3110 3180 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3180 : Segment (valid true) 3180 3250 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3250 : Segment (valid true) 3250 3320 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3320 : Segment (valid true) 3320 3390 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3390 : Segment (valid true) 3390 3460 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3460 : Segment (valid true) 3460 3530 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upper3530 : Segment (valid true) 3530 3600 := span_at (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper_valid : Segment (valid true) 380 3600 := (segJoin (segJoin (segJoin (segJoin (segJoin upper380 upper450) (segJoin upper520 (segJoin upper590 upper660))) (segJoin (segJoin upper730 (segJoin upper800 upper870)) (segJoin upper940 (segJoin upper1010 upper1080)))) (segJoin (segJoin (segJoin upper1150 (segJoin upper1220 upper1290)) (segJoin upper1360 (segJoin upper1430 upper1500))) (segJoin (segJoin upper1570 (segJoin upper1640 upper1710)) (segJoin upper1780 (segJoin upper1850 upper1920))))) (segJoin (segJoin (segJoin (segJoin upper1990 upper2060) (segJoin upper2130 (segJoin upper2200 upper2270))) (segJoin (segJoin upper2340 (segJoin upper2410 upper2480)) (segJoin upper2550 (segJoin upper2620 upper2690)))) (segJoin (segJoin (segJoin upper2760 (segJoin upper2830 upper2900)) (segJoin upper2970 (segJoin upper3040 upper3110))) (segJoin (segJoin upper3180 (segJoin upper3250 upper3320)) (segJoin upper3390 (segJoin upper3460 upper3530))))))
end Erdos708.ProductClock.Moment
end

-- MomentNear.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
theorem controls_near {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) (t : ℝ) (ht : leftEnd i ≤ t) (hu : t < 9) :
    Controls g f i t := by
  obtain ⟨n,hn,hn',h₁,h₂⟩ := locate ((start_eq i).le.trans ht) hu
  apply controls_of_valid P B hn hn' h₁ h₂
  cases i
  · exact lower_valid n hn hn'
  · exact upper_valid n hn hn'
end
end Erdos708.ProductClock.Moment
end

-- ClockCellArithmetic.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
def loss (i : Bool) (n : ℕ) : ℕ :=
  if i && n-406 < 800 && 800 ≤ n+1-G then S else grad (!i) (n-406) up D1 A1
def CompactGain (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
   (∀ s : ℝ, t-1-15/1000 ≤ s → s ≤ t-1 → leftEnd (!i) ≤ s →
      slope g f (!i) s ≤ M) ∧
   52/100*M + 1004/1000*correction (t-1-15/1000) <
     8*slope g f i t - 3*correction t + t*decay t
theorem cell_pass {i : Bool} {n : ℕ} (hn : start i ≤ n) (hn' : n < 3600) :
    cell i n = true := by
  have hk := differential_pass
  rw [differential,Bool.and_eq_true] at hk
  cases i
  · exact span_elim hk.1 hn hn'
  · exact span_elim hk.2 hn hn'
theorem cell_nat {i : Bool} {n : ℕ} (hn : start i ≤ n) (hn' : n < 3600) :
    let bound := up (52*loss i n) 100 + up (1004*hu (n-406)) 1000
    (if n < 1280 then bound + 3*hu n < 8*grad i (n+1) Nat.div D0 A0
     else bound < 8*grad i (n+1) Nat.div D0 A0 + 5*hd (n+1)) := by
  have h := cell_pass hn hn'
  unfold cell at h
  dsimp only at h ⊢
  split
  · rename_i hn0
    rw [ite_eq_left (show n < R from hn0)] at h
    exact of_decide_eq_true h
  · rename_i hn0
    rw [ite_eq_right (show ¬ n < R from hn0)] at h
    exact of_decide_eq_true h
theorem trunc_time {n : ℕ} {t : ℝ} (ht : grid n ≤ t) :
    S * correction (t-1-15/1000) ≤ hu (n-406) := by
  apply le_trans _ (h_grid (n-406)).2
  apply mul_le_mul_of_nonneg_left _ Spos.le
  by_cases hm : 406 ≤ n
  · apply correction_mono
    unfold grid at *
    rw [Nat.cast_sub hm]
    push_cast
    linarith only [ht]
  · have h0 : n-406 = 0 := by omega
    rw [h0,correction_at (by norm_num [grid] : grid 0 ≤ 16/5)]
    exact correction_bound _
theorem cell_lift {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {n : ℕ} {t : ℝ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    52/100*((loss i n:ℝ)/S) + 1004/1000*correction (t-1-15/1000) <
       8*slope g f i t - 3*correction t + t*decay t := by
  have hi := cell_nat hn hn'
  dsimp only at hi
  have htg : leftEnd i ≤ t := (start_eq i).symm.le.trans ((grid_mono hn).trans ht)
  have hgrad := (gradient P B (i := i) (n := n+1) (by omega) (by omega)).1.trans
    (mul_le_mul_of_nonneg_left (P.slope_mono htg ht'.le) Spos.le)
  have hchild := trunc_time ht
  have hl := round_up (52*loss i n) 100 (by norm_num)
  have hr := round_up (1004*hu (n-406)) 1000 (by norm_num)
  push_cast at hl hr
  apply lt_of_mul_lt_mul_left _ Spos.le
  have hhdiv : (S:ℝ) * ((loss i n:ℝ)/S) = loss i n := mul_div_cancel₀ _ Spos.ne'
  split at hi
  · rename_i hn0
    have hn1 : grid (n+1) ≤ 16/5 :=
      (grid_mono (show n+1 ≤ 1280 by omega)).trans (by norm_num [grid])
    have hhh := (mul_le_mul_of_nonneg_left (correction_mono ht) Spos.le).trans (h_grid n).2
    rw [decay, ite_eq_left (ht'.trans_le hn1)]
    have hnat : ((up (52*loss i n) 100 : ℕ):ℝ) +
        ↑(up (1004*hu (n-406)) 1000) + 3*(hu n:ℝ) < 8*(grad i (n+1) Nat.div D0 A0:ℝ) :=
      by exact_mod_cast hi
    linarith only [hnat,hl,hr,hgrad,hchild,hhh,hhdiv]
  · rename_i hn0
    have hn1 : 16/5 ≤ grid n :=
      (show (16/5:ℝ) ≤ grid 1280 by norm_num [grid]).trans (grid_mono (by omega))
    have hhh := (h_grid (n+1)).1.trans
      (mul_le_mul_of_nonneg_left (correction_mono ht'.le) Spos.le)
    rw [decay_eq (hn1.trans ht)]
    have hnat : ((up (52*loss i n) 100 : ℕ):ℝ) +
        ↑(up (1004*hu (n-406)) 1000) < 8*(grad i (n+1) Nat.div D0 A0:ℝ) +
        5*(hd (n+1):ℝ) := by exact_mod_cast hi
    linarith only [hnat,hl,hr,hgrad,hchild,hhh,hhdiv]
end
end Erdos708.ProductClock
end

-- ClockTail.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
theorem decay_grid {g f : ℝ → ℝ} (B : GridBounds g f) {n : ℕ}
    (hn : 2760 ≤ n) (hu : n < 3200) :
    (g (grid n)+f (grid n)) * grid (n+1)^8 < 100 := by
  have hk := decay_pass
  rw [Erdos708.Slim.decay,Bool.and_eq_true] at hk
  have hm := span_elim hk.1 hn hu
  have hN : (D1 n+A1 n)*(n+1)^8 < 100*S*G^8 := of_decide_eq_true hm
  have hR : ((D1 n:ℝ)+A1 n)*((n:ℝ)+1)^8 < 100*S*(400:ℝ)^8 := by
    unfold G at hN
    exact_mod_cast hN
  have hg := (B.minus n (by omega)).2
  have hf := (B.plus n (by omega) (by omega)).2
  have hgr : grid (n+1)^8 = ((n:ℝ)+1)^8 / 400^8 := by
    rw [grid,div_pow,Nat.cast_add,Nat.cast_one]
  rw [hgr,←mul_div_assoc]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 400^8)).mpr
  apply lt_of_mul_lt_mul_left _ Spos.le
  unfold grid
  linarith only [hR,mul_le_mul_of_nonneg_right (add_le_add hg hf)
    (show 0 ≤ ((n:ℝ)+1)^8 by positivity)]
theorem decay_band {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 69/10 ≤ t) (ht' : t < 8) :
    (g t + f t)*t^8 < 100 := by
  obtain ⟨n,hn,_,hl,hu⟩ := locate (k := 2760)
    (show grid 2760 ≤ t from (by norm_num [grid]; linarith)) (by linarith)
  have hn' : n < 3200 := by
    by_contra! h
    have h1 : 8 ≤ grid n :=
      (show (8:ℝ) ≤ grid 3200 by norm_num [grid]).trans (grid_mono h)
    linarith only [hl,h1,ht']
  have h2 : 19/20 ≤ grid n :=
    (show (19/20:ℝ) ≤ grid 2760 by norm_num [grid]).trans (grid_mono hn)
  have hg := add_le_add (P.lower_mono _ _ hl) (P.upper_mono _ _ h2 hl)
  exact lt_of_le_of_lt
    (mul_le_mul hg (pow_le_pow_left₀ (by linarith) hu.le 8)
      (by positivity) (add_nonneg (P.lower_pos _).le (P.upper_pos _ h2).le))
    (decay_grid B hn hn')
theorem eighth_ratio {t : ℝ} (ht : 8 ≤ t) : t^8 ≤ t*(t-1)^8 := by
  have h1 : t ≤ 8/7*(t-1) := by linarith
  have hr : (8/7:ℝ)^8 ≤ t := (show (8/7:ℝ)^8 ≤ 8 by norm_num).trans ht
  have h2 := pow_le_pow_left₀ (by linarith) h1 8
  rw [mul_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right hr (by positivity))
theorem decay_tail {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 69/10 ≤ t) :
    (g t + f t)*t^8 < 100 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t-8)
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact decay_band P B ht (by linarith)
  | succ n ih =>
    rcases lt_or_ge t 8 with hh | hh
    · exact decay_band P B ht hh
    push_cast at hn
    have hs := ih (t := t-1) (by linarith) (by linarith)
    have hp := add_pos (P.lower_pos t) (P.upper_pos t (by linarith))
    have hq := P.tail t (by linarith)
    linarith only [hs, mul_le_mul_of_nonneg_left (eighth_ratio hh) hp.le,
      mul_le_mul_of_nonneg_right hq (show 0 ≤ (t-1)^8 by positivity)]
end
end Erdos708.ProductClock
end

-- MomentTail.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wide_pass : span 2360 2760
    (fun n ↦ decide ((D1 n+A1 n)*(n+1)^8 < 1000*S*G^8)) = true := by
  decide +kernel
theorem wide_grid {g f : ℝ → ℝ} (B : GridBounds g f) {n : ℕ}
    (hn : 2360 ≤ n) (hu : n < 2760) :
    (g (grid n)+f (grid n)) * grid (n+1)^8 < 1000 := by
  have hm := span_elim wide_pass hn hu
  have hN : (D1 n+A1 n)*(n+1)^8 < 1000*S*G^8 := of_decide_eq_true hm
  have hR : ((D1 n:ℝ)+A1 n)*((n:ℝ)+1)^8 < 1000*S*(400:ℝ)^8 := by
    unfold G at hN
    exact_mod_cast hN
  have hg := (B.minus n (by omega)).2
  have hf := (B.plus n (by omega) (by omega)).2
  have hgr : grid (n+1)^8 = ((n:ℝ)+1)^8 / 400^8 := by
    rw [grid,div_pow,Nat.cast_add,Nat.cast_one]
  rw [hgr,←mul_div_assoc]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 400^8)).mpr
  apply lt_of_mul_lt_mul_left _ Spos.le
  unfold grid
  linarith only [hR,mul_le_mul_of_nonneg_right (add_le_add hg hf)
    (show 0 ≤ ((n:ℝ)+1)^8 by positivity)]
theorem wide_band {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 59/10 ≤ t) (ht' : t < 69/10) :
    (g t + f t)*t^8 < 1000 := by
  obtain ⟨n,hn,_,hl,hu⟩ := locate (k := 2360)
    (show grid 2360 ≤ t from (by norm_num [grid]; linarith)) (by linarith)
  have hn' : n < 2760 := by
    by_contra! h
    have h1 : 69/10 ≤ grid n :=
      (show (69/10:ℝ) ≤ grid 2760 by norm_num [grid]).trans (grid_mono h)
    linarith only [hl,h1,ht']
  have h2 : 19/20 ≤ grid n :=
    (show (19/20:ℝ) ≤ grid 2360 by norm_num [grid]).trans (grid_mono hn)
  have hg := add_le_add (P.lower_mono _ _ hl) (P.upper_mono _ _ h2 hl)
  exact lt_of_le_of_lt
    (mul_le_mul hg (pow_le_pow_left₀ (by linarith) hu.le 8)
      (by positivity) (add_nonneg (P.lower_pos _).le (P.upper_pos _ h2).le))
    (wide_grid B hn hn')
theorem wide_tail {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 59/10 ≤ t) : (g t+f t)*t^8 < 1000 := by
  rcases lt_or_ge t (69/10) with h|h
  · exact wide_band P B ht h
  · linarith only [decay_tail P B h]
theorem ratios {t u : ℝ} (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) :
    t^8 ≤ 3*u^8 ∧ t^8 ≤ 8*(u-1)^8 ∧ t^8 ≤ 28*(u-2)^8 := by
  have h1 : t ≤ 9000/7975*u := by linarith
  have h2 : t ≤ 9000/6975*(u-1) := by linarith
  have h3 : t ≤ 9000/5975*(u-2) := by linarith
  have hp : 0 ≤ t := by linarith
  have h4 := pow_le_pow_left₀ hp h1 8
  have h5 := pow_le_pow_left₀ hp h2 8
  have h6 := pow_le_pow_left₀ hp h3 8
  rw [mul_pow] at h4 h5 h6
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right
    (show (9000/7975 : ℝ)^8 ≤ 3 by norm_num) (by positivity)),
    h5.trans (mul_le_mul_of_nonneg_right
    (show (9000/6975 : ℝ)^8 ≤ 8 by norm_num) (by positivity)),
    h6.trans (mul_le_mul_of_nonneg_right
    (show (9000/5975 : ℝ)^8 ≤ 28 by norm_num) (by positivity))⟩
end
end Erdos708.ProductClock.Moment
end

-- ClockCells.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
theorem loss_bound {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {n : ℕ} {s t : ℝ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1))
    (hlo : t-1-15/1000 ≤ s) (hhi : s ≤ t-1) (hs : leftEnd (!i) ≤ s) :
    slope g f (!i) s ≤ (loss i n:ℝ)/S := by
  by_cases ha : start (!i) ≤ n-406
  · have h1 : 406 ≤ n := by cases i <;> norm_num [start] at ha <;> omega
    have h2 : grid (n-406) ≤ s := by
      unfold grid at *
      rw [Nat.cast_sub h1]
      push_cast
      linarith only [ht,hlo]
    have hl : loss i n = grad (!i) (n-406) up D1 A1 := by
      cases i
      · simp [loss]
      · change 800 ≤ n-406 at ha
        simp [loss,not_lt_of_ge ha]
    rw [hl]
    apply (le_div_iff₀ Spos).mpr
    rw [mul_comm]
    have h3 := (start_eq _).symm.le.trans (grid_mono ha)
    exact (mul_le_mul_of_nonneg_left (P.slope_mono h3 h2) Spos.le).trans
      (gradient P B ha (by omega)).2
  · cases i
    · change 800 ≤ n at hn
      change ¬ 380 ≤ n-406 at ha
      omega
    · change 2 ≤ s at hs
      change ¬ 800 ≤ n-406 at ha
      have h3 : 800 ≤ n+1-G := by
        by_contra! h
        have h4 : n+1 ≤ 1200 := by unfold G at h; omega
        have h5 : grid (n+1) ≤ 3 :=
          (grid_mono h4).trans (by norm_num [grid])
        linarith only [hs,hhi,ht',h5]
      have hl : loss true n = S := by
        simp [loss,Nat.lt_of_not_ge ha,h3]
      rw [hl,div_self Spos.ne']
      exact (P.slope_mono (i := false) (t := 2) le_rfl hs).trans P.slope_top.le
theorem compact_gain {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) (ht' : t < 9) :
    CompactGain g f i t := by
  obtain ⟨n,hn,hn',hl,hu⟩ := locate ((start_eq i).le.trans ht) ht'
  exact ⟨(loss i n:ℝ)/S,div_nonneg (by positivity) Spos.le,
    fun _ h1 h2 h3 ↦ loss_bound P B hn hn' hl hu h1 h2 h3,
    cell_lift P B hn hn' hl hu⟩
end
end Erdos708.ProductClock
end
