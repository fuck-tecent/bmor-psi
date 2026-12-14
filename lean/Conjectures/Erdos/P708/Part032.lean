import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P708.Part030
import Conjectures.Erdos.P708.Part031

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- SlimTrap.lean
section
namespace Erdos708.Slim
noncomputable def knot (g : ℝ → ℝ) (n : ℕ) := g ((n:ℝ)/400)
def Trap (g f : ℝ → ℝ) : Prop := ∀ n : ℕ, 800 ≤ n → n < 3600 →
  (n:ℝ)*knot g n - (knot f (n-400) + knot f (n-400+1))/2 ≤
    ((n:ℝ)+1)*knot g (n+1) ∧
  ((n:ℝ)+1)*knot g (n+1) ≤
    (n:ℝ)*knot g n - (knot f (n-400) + knot f (n-400+1))/2 + 1/(3*400^2)
end Erdos708.Slim
end

-- SlimLift.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
set_option maxHeartbeats 1000000 in
private theorem sub_lower {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (a:ℝ) - b ≤ x) : ((a-b:ℕ):ℝ) ≤ x := by
  rcases le_total b a with hb|hb
  · rwa [Nat.cast_sub hb]
  · rw [Nat.sub_eq_zero_of_le hb, Nat.cast_zero]
    exact hx
set_option maxHeartbeats 1000000 in
private theorem sub_upper {a b : ℕ} {x : ℝ} (h : x ≤ (a:ℝ) - b) :
    x ≤ ((a-b:ℕ):ℝ) := by
  apply h.trans
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (by omega : a ≤ a-b+b)
set_option maxHeartbeats 1000000 in
private theorem lift_step {l u a b : ℕ → ℕ} {g f : ℝ → ℝ}
    {n : ℕ} (hn : 800 ≤ n) (hn' : n < 3600)
    (hnn : 0 ≤ knot g (n+1)) (ht : Trap g f)
    (h : trapezoid l u a b n = true)
    (hg : (l n : ℝ) ≤ S*knot g n ∧ S*knot g n ≤ u n)
    (hf : ∀ q ∈ [n-400,n-400+1], (a q : ℝ) ≤ S*knot f q ∧ S*knot f q ≤ b q) :
    (l (n+1):ℝ) ≤ S*knot g (n+1) ∧ S*knot g (n+1) ≤ u (n+1) := by
  unfold trapezoid at h
  dsimp only [G] at h
  obtain ⟨hl,_,hu,_⟩ := of_decide_eq_true h
  have hf₀ := hf (n-400) (by simp)
  have hf₁ := hf (n-400+1) (by simp)
  have hnn' := mul_nonneg Spos.le hnn
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hn1 : 0 < ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [hl, hu]
  constructor
  · apply (round_down _ _ (Nat.succ_pos n)).trans
    apply (div_le_iff₀ hn1).mpr
    apply sub_lower (mul_nonneg hnn' hn1.le)
    have hav := round_up (b (n-400)+b (n-400+1)) 2 (by decide)
    push_cast at hav ⊢
    linarith only [mul_le_mul_of_nonneg_left (ht n hn hn').1 Spos.le,
      mul_le_mul_of_nonneg_left hg.1 hn0, hf₀.2,hf₁.2,hav]
  · apply le_trans _ (round_up _ _ (Nat.succ_pos n))
    apply (le_div_iff₀ hn1).mpr
    apply sub_upper
    have hav := round_down (a (n-400)+a (n-400+1)) 2 (by decide)
    have herr := round_up S (3*400^2) (by decide)
    push_cast at hav herr ⊢
    linarith only [mul_le_mul_of_nonneg_left (ht n hn hn').2 Spos.le,
      mul_le_mul_of_nonneg_left hg.2 hn0,hf₀.1,hf₁.1,hav,herr]
set_option maxHeartbeats 1000000 in
theorem gridBounds_of_ladder {g f : ℝ → ℝ} {κ : ℝ}
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (hg : ∀ n ≤ 800, knot g n = κ)
    (hf : ∀ n : ℕ, 380 ≤ n → n ≤ 800 → knot f n = 800/(n:ℝ)-κ)
    (ng : ∀ n ≤ 3600, 0 ≤ knot g n)
    (nf : ∀ n : ℕ, 380 ≤ n → n ≤ 3600 → 0 ≤ knot f n)
    (gt : Trap g f) (ft : Trap f g) : GridBounds g f := by
  have hp := ladder_pass
  rw [ladder, Bool.and_eq_true] at hp
  obtain ⟨iniP,stepP⟩ := hp
  suffices both : ∀ n : ℕ, n ≤ 3600 →
      ((D0 n:ℝ) ≤ S*knot g n ∧ S*knot g n ≤ D1 n) ∧
      (380 ≤ n → (A0 n:ℝ) ≤ S*knot f n ∧ S*knot f n ≤ A1 n)
    from ⟨fun n hn => (both n hn).1,fun n h hn => (both n hn).2 h⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ 800
    · have hi := span_elim iniP (Nat.zero_le n) (by omega)
      unfold ini at hi
      rw [Bool.and_eq_true] at hi
      obtain ⟨hd,ha⟩ := hi
      obtain ⟨he,he'⟩ := of_decide_eq_true hd
      constructor
      · rw [he,he',hg _ h]; exact hk
      intro h3
      rw [ite_eq_right (not_lt.mpr h3)] at ha
      obtain ⟨ha₀,ha₁⟩ := of_decide_eq_true ha
      rw [ha₀,ha₁]
      have hh : (S:ℝ)*knot f n = (↑(2*G*S:ℕ):ℝ)/n - S*κ := by
        rw [hf n h3 h]
        unfold G
        push_cast
        ring
      constructor
      · apply sub_lower (mul_nonneg Spos.le (nf n h3 hn))
        linarith only [hh, hk.2, round_down (2*G*S) n (by omega)]
      · apply sub_upper
        linarith only [hh, hk.1, round_up (2*G*S) n (by omega)]
    · cases n with
      | zero => omega
      | succ n =>
        have h8 : 800 ≤ n := by omega
        have h36 : n < 3600 := by omega
        have hs := span_elim stepP h8 h36
        rw [recStep, Bool.and_eq_true] at hs
        obtain ⟨h₀,h₁⟩ := hs
        have prev := ih n (by omega) (by omega)
        constructor
        · apply lift_step h8 h36 (ng _ hn) gt h₀ prev.1
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          exact (ih q (by omega) (by omega)).2 (by omega)
        · intro h3
          apply lift_step h8 h36 (nf _ h3 hn) ft h₁ (prev.2 (by omega))
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          exact (ih q (by omega) (by omega)).1
end Erdos708.Slim
end

-- ClockDyadic.lean
section
namespace Erdos708.ProductClock
noncomputable section
structure Band (F Y : ℝ → ℝ) (a b : ℝ) : Prop where
  sec : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    (y-x)*Y y ≤ F x - F y ∧ F x - F y ≤ (y-x)*Y x
  mid : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    0 ≤ Y x + Y y - 2*Y ((x+y)/2) ∧ Y x + Y y - 2*Y ((x+y)/2) ≤ (y-x)^2
def gap (F Y : ℝ → ℝ) (x y : ℝ) : ℝ := (y-x)*(Y x+Y y)/2 - (F x-F y)
def osc (Y : ℝ → ℝ) (x y : ℝ) : ℝ := (y-x)*(Y x-Y y)
namespace Band
variable {F Y : ℝ → ℝ} {a b : ℝ}
theorem dyadic (B : Band F Y a b) (n : ℕ)
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    -(osc Y x y) ≤ 2^n * gap F Y x y ∧
      2^n * (gap F Y x y - (y-x)^3/3) ≤ osc Y x y := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨hl,hu⟩ := B.sec x y hx hxy hy
    have h3 : 0 ≤ (y-x)^3 := pow_nonneg (sub_nonneg.mpr hxy) _
    unfold gap osc
    constructor <;> linarith only [hl,hu,h3]
  | succ n ih =>
    let m := (x+y)/2
    have h1 : x ≤ m := by unfold m; linarith only [hxy]
    have h2 : m ≤ y := by unfold m; linarith only [hxy]
    obtain ⟨l1,u1⟩ := ih hx h1 (h2.trans hy)
    obtain ⟨l2,u2⟩ := ih (hx.trans h1) h2 hy
    obtain ⟨h3,h4⟩ := B.mid x y hx hxy hy
    have hmul : 0 ≤ (2:ℝ)^n * (y-x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
    have h5 := mul_nonneg hmul h3
    have h6 := mul_le_mul_of_nonneg_left h4 hmul
    rw [pow_succ]
    unfold gap osc at *
    unfold m at l1 l2 u1 u2
    exact ⟨by linarith only [l1,l2,h5],by linarith only [u1,u2,h6]⟩
theorem vanish {d L : ℝ} (h : ∀ n : ℕ, 2^n*d ≤ L) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L/d) (show (1:ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (h n)) ((div_lt_iff₀ hd).mp hn)
theorem trapezoid (B : Band F Y a b) (hab : a ≤ b) :
    0 ≤ gap F Y a b ∧ gap F Y a b ≤ (b-a)^3/3 := by
  have h := fun n ↦ B.dyadic n le_rfl hab le_rfl
  constructor
  · have h0 : -(gap F Y a b) ≤ 0 := by
      apply vanish (L := osc Y a b)
      intro n
      linarith only [(h n).1]
    linarith only [h0]
  · exact sub_nonpos.mp (vanish (L := osc Y a b) fun n ↦ (h n).2)
end Band
end
end Erdos708.ProductClock
end

-- ClockTrap.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
def Secants (g f : ℝ → ℝ) : Prop :=
  ∀ i u v, leftEnd i ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      u*level g f i u - v*level g f i v = (v-u)*level g f (!i) z
def Midpoints (g f : ℝ → ℝ) : Prop :=
  ∀ i a b, 1 ≤ a → a ≤ b → (b ≤ 2 ∨ 2 ≤ a) →
    0 ≤ level g f i a + level g f i b - 2*level g f i ((a+b)/2) ∧
    level g f i a + level g f i b - 2*level g f i ((a+b)/2) ≤ (b-a)^2
namespace Delay
variable {g f : ℝ → ℝ}
theorem mono_one (P : Delay g f) (i : Bool) {u v : ℝ} (h1 : 1 ≤ u) (hu : u ≤ v) :
    level g f i v ≤ level g f i u := by
  cases i
  · exact P.lower_mono _ _ hu
  · exact P.upper_mono _ _ (by linarith) hu
theorem band_of_mid (P : Delay g f) (R : Secants g f) (M : Midpoints g f)
    (i : Bool) {a b : ℝ} (ha : 2 ≤ a) (hc : b ≤ 3 ∨ 3 ≤ a) :
    Band (fun x ↦ x*level g f i x) (fun x ↦ level g f (!i) (x-1)) a b where
  sec := by
    intro x y hx hxy _
    have h1 : leftEnd i ≤ x := by cases i <;> norm_num [leftEnd] <;> linarith
    obtain ⟨z,hl,hu,he⟩ := R i x y h1 hxy
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_left (P.mono_one _ (by linarith) hu) (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_left (P.mono_one _ (by linarith) hl) (sub_nonneg.mpr hxy)⟩
  mid := by
    intro x y hx hxy hy
    have h2 : y-1 ≤ 2 ∨ 2 ≤ x-1 := by
      rcases hc with h|h
      · left; linarith
      · right; linarith
    have h3 := M (!i) (x-1) (y-1) (by linarith) (by linarith) h2
    rw [show (x-1+(y-1))/2 = (x+y)/2-1 by ring,show y-1-(x-1)=y-x by ring] at h3
    exact h3
theorem trapezoid (P : Delay g f) (R : Secants g f) (M : Midpoints g f)
    (i : Bool) : Trap (level g f i) (level g f (!i)) := by
  intro n hn _
  have ha : 2 ≤ grid n :=
    (show 2 ≤ grid 800 by norm_num [grid]).trans (grid_mono hn)
  have hb : grid (n+1) ≤ 3 ∨ 3 ≤ grid n := by
    rcases le_or_gt 1200 n with h | h
    · exact Or.inr ((show 3 ≤ grid 1200 by norm_num [grid]).trans (grid_mono h))
    · exact Or.inl ((grid_mono (show n+1 ≤ 1200 by omega)).trans (by norm_num [grid]))
  have h := (P.band_of_mid R M i ha hb).trapezoid (grid_mono (Nat.le_succ _))
  unfold gap at h
  dsimp only at h
  rw [grid_prev (by omega : 400 ≤ n),grid_prev (by omega : 400 ≤ n+1),
      show n+1-400=n-400+1 by omega] at h
  have hdiff : grid (n+1)-grid n = 1/400 := by
    unfold grid
    push_cast
    ring
  rw [hdiff] at h
  have ha' : (n:ℝ) = 400*grid n := by unfold grid; ring
  have hb' : (n:ℝ)+1 = 400*grid (n+1) := by unfold grid; push_cast; ring
  change (n:ℝ)*level g f i (grid n) -
      (level g f (!i) (grid (n-400)) + level g f (!i) (grid (n-400+1)))/2 ≤
      ((n:ℝ)+1)*level g f i (grid (n+1)) ∧
    ((n:ℝ)+1)*level g f i (grid (n+1)) ≤ (n:ℝ)*level g f i (grid n) -
      (level g f (!i) (grid (n-400)) + level g f (!i) (grid (n-400+1)))/2 + 1/(3*400^2)
  rw [hb',ha']
  constructor <;> linarith only [h.1,h.2]
end Delay
end
end Erdos708.ProductClock
end

-- ClockProfiles.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
theorem compact_profiles {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) :
    Compact.Profiles (level g f i) (level g f (!i)) correction (leftEnd i) where
  pos := left_pos i
  g_nonneg := fun _ h ↦ (P.pos h).le
  f_nonneg := fun _ h ↦ (P.opp_pos h).le
  h_nonneg := fun _ ↦ (correction_pos _).le
  g_mono := fun _ _ h1 h2 ↦ P.mono h1 h2
  h_mono := fun _ _ h1 ↦ correction_mono h1
  local_data := by
    intro t ht
    obtain ⟨M,hM,hm,h6⟩ := gain P B ht
    refine ⟨slope g f i t,decay t,M,P.slope_pos ht,decay_nonneg _,P.right _ _ ht,
      correction_falls _,?_,fun _ _ hd hd' hu ↦ P.child ht hM hm hd hd' hu,h6⟩
    rw [slope_eq ht,mul_div_cancel₀ _ ((left_pos i).trans_le ht).ne']
theorem original_profiles {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) :
    Profiles (level g f i) (level g f (!i)) correction (leftEnd i) where
  pos := left_pos i
  g_nonneg := fun _ h ↦ (P.pos h).le
  f_nonneg := fun _ h ↦ (P.opp_pos (i := i) (by linarith only [h])).le
  h_nonneg := fun _ ↦ (correction_pos _).le
  g_mono := fun _ _ h1 h2 ↦ P.mono h1 h2
  h_mono := fun _ _ h1 ↦ correction_mono h1
  local_data := by
    intro t ht
    obtain ⟨M,hM,hm,h6⟩ := gain P B ht
    refine ⟨slope g f i t,decay t,M,P.slope_pos ht,decay_nonneg _,P.right _ _ ht,
      correction_falls _,?_,fun _ _ hd hd' hu ↦ P.child ht hM hm hd (by linarith) hu,?_⟩
    · rw [slope_eq ht,mul_div_cancel₀ _ ((left_pos i).trans_le ht).ne']
    · have hl : t-1-15/1000 ≤ t-1-62/10000 := by linarith
      linarith only [h6,hM,correction_mono hl,correction_pos (t-1-15/1000)]
end
end Erdos708.ProductClock
end

-- ClockComplete.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim Erdos708.Buchstab
noncomputable section
structure KernelProfiles (g f : ℝ → ℝ) (κ : ℝ) : Prop where
  delay : Delay g f
  initial : ∀ t : ℝ, t < 2 → g t = κ
  grid : GridBounds g f
  minus : Compact.Profiles g f correction 2
  plus : Compact.Profiles f g correction (19/20)
  terminal : Compact.Terminal g f correction κ
namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ}
theorem enclosure (P : Equations g f κ) (hc : EulerValue κ)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) : GridBounds g f := by
  have hd := P.delay hc
  have m : Midpoints g f := fun i _ _ ha hab hcell ↦ P.midpoint hc i ha hab hcell
  refine gridBounds_of_ladder hk ?_ ?_ ?_ ?_
    (hd.trapezoid P.step m false) (hd.trapezoid P.step m true)
  · intro n hn
    apply P.lower
    have hn' : (n:ℝ) ≤ 800 := by exact_mod_cast hn
    linarith only [hn']
  · intro n hn hu
    have hn' : 380 ≤ (n:ℝ) := by exact_mod_cast hn
    have hu' : (n:ℝ) ≤ 800 := by exact_mod_cast hu
    have h1 := P.upper ((n:ℝ)/400) (by linarith) (by linarith)
    unfold knot
    rw [show 800/(n:ℝ) = 2/((n:ℝ)/400) by ring]
    linarith only [h1]
  · exact fun n _ ↦ (hd.lower_pos _).le
  · intro n hn _
    have hn' : 380 ≤ (n:ℝ) := by exact_mod_cast hn
    exact (hd.upper_pos _ (by linarith only [hn'])).le
theorem profiles (P : Equations g f κ) (hc : EulerValue κ)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) : KernelProfiles g f κ := by
  have D := P.delay hc
  have B := P.enclosure hc hk
  refine ⟨D, fun t ht ↦ P.lower t ht.le, B, compact_profiles D B false,
    compact_profiles D B true, ?_⟩
  rw [← P.lower 2 le_rfl] at hk ⊢
  exact D.compact_terminal B hk.1 hk.2
end Equations
end
end Erdos708.ProductClock
end

-- VMarks.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
open Erdos708.Slim
def LocalLogs (L : ℝ → ℝ) := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
  (loLog n:ℝ)/S ≤ L n ∧ L n ≤ (hiLog n:ℝ)/S
theorem LocalLogs.low (h : LocalLogs L) {n a b : ℕ} (hn : 1 ≤ n) (hu : n ≤ 1000)
    (hb : 0 < b) (he : a*S ≤ loLog n*b) : (a:ℝ)/b ≤ L n := by
  apply le_trans _ (h n hn hu).1
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by norm_num [S])]
  exact_mod_cast he
theorem LocalLogs.high (h : LocalLogs L) {n a b : ℕ} (hn : 1 ≤ n) (hu : n ≤ 1000)
    (hb : 0 < b) (he : hiLog n*b ≤ a*S) : L n ≤ (a:ℝ)/b := by
  apply (h n hn hu).2.trans
  rw [div_le_div_iff₀ (by norm_num [S]) (by exact_mod_cast hb)]
  exact_mod_cast he
theorem LocalLogs.three (h : LocalLogs L) : L 3 ≤ 11/10 := by
  simpa using h.high (n:=3) (a:=11) (b:=10) (by decide) (by decide)
    (by decide) (by decide +kernel)
theorem LocalLogs.marks (h : LocalLogs L) (D : LogRules L) : Marks L := by
  constructor
  · simpa using h.low (n:=41) (a:=3) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  · simpa using h.low (n:=599) (a:=6) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  · have hu := h.high (n:=300) (a:=571) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
    norm_num at hu
    linarith
  · simpa using h.high (n:=600) (a:=32) (b:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  have h1 := h.low (n:=300) (a:=570) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := h.low (n:=100) (a:=460) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := h.high (n:=300) (a:=6) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := h.high (n:=100) (a:=5) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h1 h2 h3 h4
  rw [show (30000:ℝ) = 300*100 by norm_num,D.mul (by norm_num) (by norm_num)]
  constructor <;> linarith
end
end Erdos708.ProductClock.Recip
end

-- MomentAssembly.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Double.Problem Erdos708.Elementary
noncomputable section
structure Schedule (L : ℝ → ℝ) (κ : ℝ) (E K : ℕ → ℝ) : Prop where
  start : K 600 = 0
  composite : ∀ n : ℕ, 600 ≤ n → ¬(n+1).Prime → K (n+1) = K n
  prime : ∀ n : ℕ, 600 ≤ n → (n+1).Prime → ∃ q : ℝ,
    Step (K n) q (density (n+1)/κ) (density n/κ) (n+1:ℕ) (L (n+1:ℕ)) ∧
    K (n+1) = line (K n) q (density n/κ) (density (n+1)/κ)
  band : ∀ p : ℕ, 600 < p → p.Prime →
    1/(density p/κ)-L p ≤ 6/100 ∧ L p ≤ 20 ∨
    1/(density p/κ)-L p ≤ E p + 25/1000
variable {L g f : ℝ → ℝ} {κ : ℝ} {E K : ℕ → ℝ}
theorem Schedule.signed (S : Schedule L κ E K) (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ Erdos708.Slim.S*κ ∧ Erdos708.Slim.S*κ ≤ kh)
    (P : KernelProfiles g f κ) {p : ℕ} (hp : 600 ≤ p) :
    CorrectBound g f (fun T ↦ L T + 1/2) (K p) (density p/κ) (error (density p) p) := by
  have hg : g 2 = κ := (P.delay.cap 1 (by norm_num)).symm.trans (P.initial 1 (by norm_num))
  have hp' : 0 < κ := hg ▸ P.delay.lower_pos 2
  refine CorrectBound.sieve (K:=K) (log:=L) hp' hg ?_ S.composite ?_ ?_ hp
  · rw [S.start]
    exact moment_start D HL hk P.minus P.plus P.initial P.grid P.delay
  · intro n h h'
    obtain ⟨q,step,hq⟩ := S.prime n h h'
    rw [hq]
    exact ⟨step.args _ ⟨le_rfl,step.order⟩,step.transfer_of_grid P.delay P.grid⟩
  · intro r _ hr T hT
    rw [D.div hT (show (0:ℝ) < r by exact_mod_cast hr.pos)]
    ring
theorem Schedule.endpoint (S : Schedule L κ E K) (D : LogRules L)
    (J : Recip.LocalLogs L) (I : Counts L E) {p : ℕ} (hp : 600 < p) (hp' : p.Prime) :
    0 ≤ K p ∧ Endpoint (density p/κ) (L p) (E p) := by
  have hlog : 639/100 ≤ L p := by
    have h : (639:ℝ)/100 ≤ L (600:ℕ) := by
      simpa using J.low (n:=600) (a:=639) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
    exact h.trans (D.mono (by norm_num) (by exact_mod_cast hp.le))
  cases p with
  | zero => omega
  | succ n =>
    obtain ⟨q,step,hq⟩ := S.prime n (by omega) hp'
    have args := step.args _ ⟨le_rfl,step.order⟩
    rw [hq]
    exact ⟨(step.range _ ⟨le_rfl,step.order⟩).1,hlog,args.pos,args.bound,args.range,
      I.bound _ (by omega),S.band _ hp hp'⟩
theorem rough_from_schedule (D : LogRules L) (J : Recip.LocalLogs L)
    (I : Counts L E) (A : Schedule L κ E K) (P : KernelProfiles g f κ)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) : RoughComparison := by
  have hl : TableLogs L := fun _ _ h3 h6 ↦ J _ (by omega) (by omega)
  intro p hp N hw z
  rcases le_or_gt p 600 with h|h
  · exact small_cutoff D I hl hp h hw z
  obtain ⟨hn,hr⟩ := A.endpoint D J I h hp
  have hg : g 2 = κ := (P.delay.cap 1 (by norm_num)).symm.trans (P.initial 1 (by norm_num))
  have ht : Terminal g f correction κ := by
    rw [←hg] at hk ⊢
    exact payment P.delay P.grid hk.1
  exact large_cutoff D I P.delay ht hn (hg ▸ P.delay.lower_pos 2) hr le_rfl
    (A.signed D hl hk P h.le) hp h hw z
end
end Erdos708.ProductClock.Moment
end

-- MomentSchedule.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels
noncomputable section
variable {a R : ℕ → ℝ} {κ γ : ℝ}
theorem EulerData.schedule (P : EulerData a κ γ) (D : RampData a κ γ R) :
    Schedule Real.log κ (Signed a γ) (trajectory a γ R) where
  start := by rw [trajectory,ite_eq_left (by decide : 600 ≤ 250000),D.start]
  composite := by
    intro n hn hp
    rcases lt_or_ge n 250000 with h|h
    · rw [trajectory,ite_eq_left (by omega : n+1 ≤ 250000),trajectory,ite_eq_left h.le,
        D.composite n hn h hp]
    · rw [trajectory_next a γ R h,ite_eq_right hp,add_zero]
  prime := by
    intro n hn hp
    have H := D.edge P.positive hn hp
    rcases lt_or_ge n 250000 with h|h
    · have hc : 0 ≤ R n := by rw [←D.start];exact D.mono le_rfl hn h.le
      have hc' : R (n+1) ≤ 9/100 := (D.mono (n:=n+1) (by omega) (by omega) le_rfl).trans
        (by linarith only [D.anchor.2])
      rw [trajectory,ite_eq_left h.le,trajectory,ite_eq_left (show n+1 ≤ 250000 by omega)]
      exact ⟨_,H.ramp (D.low n hn h hp) (D.high n hn h hp) hc hc' (D.prime n hn h hp)⟩
    · have J := P.endpoint h hp H
      have he := trajectory_next a γ R h
      rw [ite_eq_left hp,Jump,weighted_prime P.weights hp,
        show Real.log ↑(n+1:ℕ) / ↑(n+1:ℕ) / 2 =
          Real.log ↑(n+1:ℕ) / (2*↑(n+1:ℕ)) by ring] at he
      exact ⟨_,J.assemble (P.running D h) (P.running D (h.trans n.le_succ)) he⟩
  band := by
    rintro (_|n) hn hp
    · omega
    have hn' : 600 ≤ n := by omega
    rcases lt_or_ge n 250000 with h|h
    · have h1 := D.high n hn' h hp
      have h2 : (↑(n+1:ℕ):ℝ) ≤ 250000 := by exact_mod_cast (show n+1 ≤ 250000 by omega)
      have h3 := Real.log_le_log (by positivity) h2
      exact Or.inl ⟨by linarith only [h1],by linarith only [h3,cap_real]⟩
    · exact Or.inr (P.endpoint h hp (D.edge P.positive hn' hp)).upper
end
end Erdos708.ProductClock.Moment
end

-- MomentIdentify.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
def MertensLimit (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |density n * Real.log n - κ| ≤ ε
theorem log_stable {y κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε)
    (hy : |y-κ| ≤ min (κ/2) (κ*ε/4)) :
    |Real.log y - Real.log κ| ≤ ε/2 := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp hy
  have hy' : κ/2 ≤ y := by linarith only [(abs_le.mp h1).1]
  have hp : 0 < y := by linarith
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  apply abs_le.mpr
  constructor
  · have h := real_log_laws.tangent hp hk
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,h3,mul_le_mul_of_nonneg_right hy' he.le]
  · have h := real_log_laws.tangent hk hp
    apply le_of_mul_le_mul_left _ hk
    linarith only [h,h4,mul_pos hk he]
theorem identify {a : ℕ → ℝ} {κ γ : ℝ} (hk : 0 < κ) (heq : Real.log κ = -γ)
    (hm : MertensLimit κ) (ht : Truncation a) : Cancel.Identified a γ := by
  intro ε hε
  obtain ⟨N,hN⟩ := hm (min (κ/2) (κ*ε/4)) (by positivity)
  obtain ⟨m,hm',h1⟩ := Cancel.log_large (1/ε) (max N 250000)
  refine ⟨m,fun n hn ↦ ?_⟩
  have hh := hm'.trans hn
  have hh' : 250000 ≤ n := (le_max_right _ _).trans hh
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have h2 := h1.trans (Real.log_le_log hp (by exact_mod_cast hn : (m:ℝ) ≤ n))
  have hx : 0 < Real.log n := (by positivity : 0 < 1/ε).trans_le h2
  have h3 := log_stable hk hε (hN _ ((le_max_left _ _).trans hh))
  rw [Real.log_mul (density_pos n).ne' hx.ne',heq] at h3
  have h4 : (16/1000)/Real.log n ≤ ε/2 :=
    (div_le_iff₀ hx).mpr (by linarith only [(div_le_iff₀ hε).mp h2])
  obtain ⟨h5,h6⟩ := ht _ hh'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h3).2,h4,h6],
    by linarith only [(abs_le.mp h3).1,h5,hε]⟩
end
end Erdos708.ProductClock.Moment
end
