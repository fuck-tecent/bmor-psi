import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Triples
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsO
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsD
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsT
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsS
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsJO
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsJR
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Limits
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.CellsG

/-!
A strict increase of the gaps forces another increase. In an
infinite increasing sequence the compactness argument gives a
uniform expansion over two steps and an upper bound on logarithmic
spacing. The radii would stay bounded. Hence the gaps stabilize.
-/

noncomputable section
namespace MaxTerm513.Trio
open Filter Finset
open scoped Topology

open Packed Box
variable (T : Trio)

theorem repeated (hp : T.p < T.D) (hq : T.q = T.D) : False := by
  have h1 := small_ndvd T.hp hp
  have h0 := T.hp
  by_cases h₂ : T.D ∣ T.p*2
  · obtain ⟨j,he,hj,hj'⟩ := within_multiple T.hD (by omega) (k := 2) (by omega) h₂
    rw [show j=1 by omega,mul_one] at he
    refine T.drop (A := gridO) (U := taperO) (h := 2) (r := 1) closedO (by decide)
      (by decide) T.hp (by omega) (by omega) hq ?_
    intro k hk
    simpa only [show (gridO.h:ℝ)/5 = 0 by norm_num [gridO]] using
      T.ordinary (show T.p ≤ T.p*(1:ℕ) by norm_num) h1 hk
  by_cases h₃ : T.D ∣ T.p*3
  · obtain ⟨j,he,hj,hj'⟩ := within_multiple T.hD (by omega) (k := 3) (by omega) h₃
    obtain ⟨m,hm,hD,hm'⟩ : ∃ m : ℤ, 0 < m ∧ T.D=m*3 ∧ T.p ≤ m*2 := by
      rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
      · exact ⟨T.p,by omega,by omega,by omega⟩
      · exact ⟨T.D-T.p,by omega,by omega,by omega⟩
    refine T.drop (A := gridT) (U := taperT) (h := 3) (r := 2) closedT (by decide)
      (by decide) hm (by omega) (by omega) hq ?_
    intro k hk
    exact T.sharp (r := m*(2:ℕ)) (by omega) h1 h₂
      (Or.inl (show (gridT.h:ℝ)/5=4/5 by norm_num [gridT])) (by norm_num [gridT]) hk
  refine T.drop (A := gridD) (U := taperD) (h := 1) (r := 1) closedD (by decide)
    (by decide) T.hD (by omega) (by omega) hq ?_
  intro k hk
  exact T.sharp (r := T.D*(1:ℕ)) (by omega) h1 h₂
    (Or.inr (show (gridD.h:ℝ)/5=1 by norm_num [gridD])) (fun _ => h₃) hk

theorem separate (hp : T.p < T.D) (hq : T.q < T.D) (hn : ¬ T.D ∣ T.p+T.q) : False := by
  rcases le_total (T.a^T.D) (T.b^T.D) with h|h
  · exact T.rich (A := gridS) (U := taperS) closedS (by decide) (by decide) hp hq hn h
  exact T.flip.rich (A := gridS) (U := taperS) closedS (by decide) (by decide) hq hp
    (by change ¬ T.D ∣ T.q+T.p; rwa [add_comm]) h

theorem same (hs : T.p+T.q=T.D) (he : T.p=T.q) : False := by
  have hp := T.hp
  have hq := T.hq
  have hu : T.D=T.p*(2:ℕ) := by omega
  have hv : T.p*(1:ℕ) = T.p := by simp
  have hf (k : ℕ) (hk : k < 3) : Fits (gridJO.h/5) c₀ (T.f k)
      (T.g T.p k) (fun _ => 0) := by
    rw [show (gridJO.h:ℝ)/5=0 by norm_num [gridJO]]
    exact T.ordinary le_rfl (small_ndvd hp (by omega)) hk
  have hg := T.scale_g (h := 2) (r := 1) hu hv.ge
  rw [hv] at hg
  have hpow : (T.a^T.p)^2+(T.b^T.p)^2 ≤ c₀^2-2 := by simpa [he] using T.power
  refine regular_pair (A := gridJO) (U := taperJO) (j := 1) (n := 2)
    (h := 2) (r := 1) closedJO (by decide) (by decide) (by decide) (T.scale_unit hp.le)
    ⟨hpow, by simp [domainD],by simp [domainD]⟩ hf (T.scale_f hu) hg
    T.f_zero T.f_one (T.g_zero _) ?_
  change ‖pivot 2 (-1) (T.g T.p) 2‖ = 1
  exact T.g_anchor _ (by omega)

end MaxTerm513.Trio
end

noncomputable section
namespace MaxTerm513.Trio
open Filter Finset
open scoped Topology

open Box Packed
variable (T : Trio)

theorem legal_joint (hp : T.p < T.q) : domainJR.Allows (jointPoint T.a T.b T.p T.q) := by
  refine ⟨T.power,by simp [domainJR],fun _ => ?_⟩
  change T.b ^ T.q < T.b ^ T.p ∧ (T.a ^ (T.q-T.p) ≤ T.a ^ T.p ∨ (T.b^T.p)^2 ≤ T.b^T.q) ∧
    (T.a^T.p ≤ T.a^(T.q-T.p) ∨ T.b^T.q ≤ (T.b^T.p)^2)
  rw [sq,← zpow_add₀ T.hb.ne']
  refine ⟨zpow_lt_zpow_right_of_lt_one₀ T.hb T.lb hp,?_⟩
  rcases le_total T.q (T.p+T.p) with he|he
  · exact ⟨Or.inr (zpow_le_zpow_right_of_le_one₀ T.hb T.lb.le he),
      Or.inl (zpow_le_zpow_right_of_le_one₀ T.ha T.la.le (by omega))⟩
  exact ⟨Or.inl (zpow_le_zpow_right_of_le_one₀ T.ha T.la.le (by omega)),
    Or.inr (zpow_le_zpow_right_of_le_one₀ T.hb T.lb.le he)⟩

theorem join_forbid {A : Grid} {U : Taper}
    (hr : (jointly A U).RuledOut domainJR) (hd : A.d = 2) (hh : A.h = 4)
    (hs : T.p+T.q=T.D) (hp : T.p < T.q) : False := by
  have hp' := T.hp
  have hq' := T.hq
  have h1 := small_ndvd hp' (show T.p < T.D by omega)
  have h2 := small_ndvd (show 0 < T.p*2 by omega) (show T.p*2 < T.D by omega)
  have hz : UnitVec (jointPoint T.a T.b T.p T.q) 4 :=
    four_unit (zpow_pos T.ha _).le (zpow_le_one₀ T.ha T.la.le hp'.le)
      (zpow_pos T.hb _).le (zpow_le_one₀ T.hb T.lb.le hq'.le)
      (zpow_pos T.ha _).le (zpow_le_one₀ T.ha T.la.le (by omega))
      (zpow_pos T.hb _).le (zpow_le_one₀ T.hb T.lb.le hp'.le)
  have hf (k : ℕ) (hk : k < 3) : Fits (A.h/5) c₀ (T.f k) (T.g T.p k) (fun _ => 0) :=
    T.sharp le_rfl h1 h2 (Or.inl (by norm_num [hh])) (by norm_num [hh]) hk
  have hx := joint_zero T.ha T.hb hs T.f_flow
  have hy := joint_one T.ha T.hb hs hp' hq' (T.g_flow le_rfl)
  have hv : pivot T.D (-T.p) (T.g T.p) 0 = 1 := by
    rw [pivot,ite_eq_left (by omega),T.g_zero]
  refine match_pair hr hd (by decide) hz (T.legal_joint hp) hf hx hy
    T.f_zero T.f_one hv ?_
  change ‖pivot T.D (-T.p) (T.g T.p) 2‖ = 1
  rw [pivot,ite_eq_right (by omega),ite_eq_left (by omega)]
  exact T.g_anchor _ (by omega)

theorem no_peak {A : Grid} {U : Taper}
    (hr : (jointly A U).RuledOut domainJR) (hd : A.d = 2) (hh : A.h = 4)
    (hp : T.p < T.D) (hq : T.q < T.D) : False := by
  by_cases hn : T.D ∣ T.p+T.q
  · obtain ⟨j,he,hj,hj'⟩ := within_multiple T.hD (add_pos T.hp T.hq) (k := 2) (by omega) hn
    rw [show j=1 by omega,mul_one] at he
    rcases lt_trichotomy T.p T.q with hl|hl|hl
    · exact T.join_forbid hr hd hh he hl
    · exact T.same he hl
    exact T.flip.join_forbid hr hd hh (show T.q+T.p=T.D by omega) hl
  exact T.separate hp hq hn

end MaxTerm513.Trio
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem Trio.rise (T : Trio) (hp : T.p < T.D) : T.D < T.q := by
  by_contra! h
  rcases h.eq_or_lt with he|hl
  · exact T.repeated hp he
  exact T.no_peak (A := gridJR) (U := taperJR) closedJR (by decide) (by decide) hp hl

namespace Profile
variable (P : Profile)

theorem leads (j : ℕ) (hj : P.gap j < P.gap (j+1)) : P.gap (j+1) < P.gap (j+2) := by
  have hh := (P.trio j).rise (by change (P.gap j:ℤ) < P.gap (j+1); omega)
  change (P.gap (j+1):ℤ) < P.gap (j+2) at hh
  omega

def Rising := ∀ᶠ j in atTop, P.gap j < P.gap (j+1)
def Level := ∃ d : ℕ, 0 < d ∧ ∀ᶠ j in atTop, P.gap j = d

theorem dichotomy : P.Rising ∨ P.Level := by
  by_cases h : ∃ j, P.gap j < P.gap (j+1)
  · obtain ⟨j,hj⟩ := h
    left
    apply eventually_atTop.mpr
    refine ⟨j,fun i hi => ?_⟩
    induction i,hi using Nat.le_induction with
    | base => exact hj
    | succ n _ ih => exact P.leads n ih
  push Not at h
  have hm : Antitone P.gap := antitone_nat_of_succ_le h
  classical
  have hex : ∃ n, ∃ i, P.gap i = n := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  right
  refine ⟨P.gap i,P.gap_pos i,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  exact le_antisymm (hm hj) (hi.le.trans (Nat.find_min' hex ⟨j,rfl⟩))

end Profile
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box

namespace Trio
variable (T : Trio)

def x := T.a^T.D
def y := T.b^T.D

theorem unit_x : 0 < T.x ∧ T.x ≤ 1 := in_unit T.ha T.la T.hD.le
theorem unit_y : 0 < T.y ∧ T.y ≤ 1 := in_unit T.hb T.lb T.hD.le

theorem mid_f : T.f 1 0 = 1 := by simp [f,slice,T.base]

theorem right_two (hq : T.q < T.D) (k : ℕ) (hk : k < 3) :
    Fits 0 c₀ (T.f k) (T.h T.D k) (fun _ => 0) := by
  have hc : ¬ T.D ∣ T.D+T.q := fun h => small_ndvd T.hq hq ((dvd_add_right (dvd_refl _)).mp h)
  exact (T.spec k hk).double cap_pos.le T.hD hc T.turn_unit norm_one.le (T.rx_le hq.le k)

theorem loose (hq : T.q < T.D) : 2+‖T.h T.D 1 (-2)‖^2 ≤ c₀^2 := by
  have h := (T.spec 1 (by decide)).three (show T.D+T.q+T.D*(-2) < 0 by omega) T.hD
  rw [T.base,T.next,norm_one] at h
  have hl := pow_le_pow_left₀ (norm_nonneg _) (T.h_abs _ hq.le 1 (-2)) 2
  linarith only [h,hl]

theorem y_small (hq : T.q < T.D) : T.y^2 ≤ c₀^2-2 := by
  have hh := pow_le_pow_left₀ (zpow_pos T.hb T.D).le
    (zpow_le_zpow_right_of_le_one₀ T.hb T.lb.le hq.le) 2
  exact hh.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans T.power)

theorem f_move : Movement T.x T.y 1 0 T.f :=
  T.scale_f (m := T.D) (h := 1) (by norm_num)

theorem h_move (hq : T.q < T.D) : Movement T.x T.y 1 2 (T.h T.D) :=
  ((T.h_flow hq.le).scaled T.D 1 2 (by ring) (by ring)).moves
    (zpow_pos T.ha _) (zpow_pos T.hb _)

theorem cannot_shrink (V : ℕ → Trio) (hv : ∀ᶠ i in along, (V i).q < (V i).D)
    (hx : Tendsto (fun i => (V i).x) along (𝓝 0)) : False := by
  obtain ⟨b,hb,hb',hy⟩ := choose_real (a := fun i => (V i).y)
    (.of_forall fun i => ⟨(V i).unit_y.1.le,(V i).unit_y.2⟩)
  obtain ⟨F,hF⟩ := choose_track (X := fun i => (V i).f)
    (.of_forall fun i _ hk => (V i).f_bdd hk)
  obtain ⟨G,hG⟩ := choose_track (X := fun i => (V i).h (V i).D)
    (hv.mono fun i hi _ hk => (V i).h_bdd hi.le hk)
  have hf : Movement 0 b 1 0 F :=
    limit_move hx hy hF (.of_forall fun i => (V i).f_move)
  have hg : Movement 0 b 1 2 G :=
    limit_move hx hy hG (hv.mono fun i hi => (V i).h_move hi)
  have hu : 2+‖G 1 (-2)‖^2 ≤ c₀^2 := le_of_tendsto
    (((hG 1 (by decide) (-2)).norm.pow 2).const_add 2) (hv.mono fun i hi => (V i).loose hi)
  have he : b^2 ≤ c₀^2-2 :=
    le_of_tendsto (hy.pow 2) (hv.mono fun i hi => (V i).y_small hi)
  have h0 : F 1 0 = 1 := hF.const (by decide) (.of_forall fun i => (V i).mid_f)
  have hfit (k : ℕ) (hk : k < 3) :
      Fits (gridS.h/5) c₀ (reset 0 F k) (insert k) (reset 2 G k) := by
    rw [show (gridS.h:ℝ)/5=0 by norm_num [gridS]]
    by_cases ha : k = 0
    · subst k
      exact insert_fits h0 hu
    have hbl : Converging (fun _ => blank) blank := fun _ _ _ => tendsto_const_nhds
    simp only [insert,reset,ha,↓reduceIte]
    exact insert_fits_rest (fits_limit hF hG hbl hk
      (hv.mono fun i hi => (V i).right_two hi k hk))
  have hdom : domainS.Allows (two 0 b) := by
    refine ⟨?_,fun _ => hb,by simp [domainS]⟩
    simpa [domainS,two] using he
  refine regular_triple (A := gridS) (U := taperS) closedS (by decide)
    (two_unit le_rfl (by norm_num) hb hb') hdom hfit hf.reset_first
    (insert_moves b) hg.reset_first ?_ ?_ ?_ ?_
  · simp [reset,pulse,h0]
  · exact hF.const (by decide) (.of_forall fun i => (V i).f_one)
  · simp [insert,pulse]
  exact hG.const (by decide) (.of_forall fun i => (V i).h_zero _)

theorem scale_lower : ∃ ε : ℝ, 0 < ε ∧ ∀ T : Trio, T.p < T.D → ε ≤ T.y := by
  by_contra! h
  choose V hv using fun i : ℕ => h (1/(i+1:ℝ)) (by positivity)
  have ht : Tendsto (fun i => (V i).y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => (V i).unit_y.1.le) (fun i => (hv i).2.le)
  exact cannot_shrink (fun i => (V i).flip) (.of_forall fun i => (hv i).1)
    (ht.mono_left along_top)

end Trio
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def Ratio (D p : ℕ → ℤ) := Tendsto (fun i => (p i:ℝ) / D i) along (𝓝 1)

theorem ratio_power {D p : ℕ → ℤ} {a : ℕ → ℝ} {x : ℝ}
    (hD : ∀ i, 0 < D i) (ha : ∀ i, 0 < a i) (hx : 0 < x)
    (ht : Tendsto (fun i => a i ^ D i) along (𝓝 x))
    (hp : Ratio D p) : Tendsto (fun i => a i ^ p i) along (𝓝 x) := by
  unfold Ratio at hp
  have h := (Real.continuous_exp.tendsto _).comp (hp.mul (ht.log hx.ne'))
  rw [one_mul,Real.exp_log hx] at h
  refine h.congr' (.of_forall fun i => ?_)
  change Real.exp ((p i/(D i:ℝ))*Real.log (a i^D i)) = a i^p i
  have hd : (D i:ℝ) ≠ 0 := by exact_mod_cast (hD i).ne'
  rw [Real.log_zpow,← mul_assoc,div_mul_cancel₀ _ hd,← Real.log_zpow,Real.exp_log (zpow_pos (ha i) _)]

theorem ratio_large {D p : ℕ → ℤ} (hD : ∀ i, 0 < D i) (hp : Ratio D p) :
    ∀ᶠ i in along, 3 * D i < 4 * p i ∧ 4 * p i < 5 * D i := by
  unfold Ratio at hp
  filter_upwards [hp.eventually_const_lt (show (3:ℝ)/4 < 1 by norm_num),
    hp.eventually_lt_const (show (1:ℝ) < 5/4 by norm_num)] with i h1 h2
  have hd : 0 < (D i:ℝ) := by exact_mod_cast hD i
  rw [lt_div_iff₀ hd] at h1
  rw [div_lt_iff₀ hd] at h2
  constructor
  · exact_mod_cast (show (3:ℝ)*D i < 4*p i by linarith)
  exact_mod_cast (show (4:ℝ)*p i < 5*D i by linarith)

theorem near_not_div {D p : ℤ} (hp : 0 < p) (hn : p ≠ D)
    (h : 3*D < 4*p ∧ 4*p < 5*D) :
    (¬ D ∣ p) ∧ (¬ D ∣ p*2) ∧ (¬ D ∣ p*3) := by
  have hD : 0 < D := by omega
  refine ⟨fun hd => ?_,fun hd => ?_,fun hd => ?_⟩
  · obtain ⟨i,hi,hl,hu⟩ := within_multiple hD hp (k := 2) (by omega) hd
    rw [show i=1 by omega,mul_one] at hi
    contradiction
  · obtain ⟨i,hi,hl,hu⟩ := within_multiple hD (by omega) (k := 3) (by omega) hd
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> omega
  obtain ⟨i,hi,hl,hu⟩ := within_multiple hD (by omega) (k := 4) (by omega) hd
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl <;> omega

theorem near_sum {D p q : ℤ} (hD : 0 < D) (hp : 3*D < 4*p ∧ 4*p < 5*D)
    (hq : 3*D < 4*q ∧ 4*q < 5*D) (hd : D ∣ p+q) : p+q = 2*D := by
  obtain ⟨i,hi,hl,hu⟩ := within_multiple hD (by omega) (k := 3) (by omega) hd
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> omega

theorem power_converges {D d : ℕ → ℤ} {a : ℕ → ℝ} {A C : ℝ}
    (h : Tendsto (fun i => a i ^ D i) along (𝓝 A)) (hA : 0 < A)
    (e : Tendsto (fun i => a i ^ d i) along (𝓝 C)) (ha : ∀ i, 0 < a i) (n : ℤ) :
    Tendsto (fun i => (a i:ℂ)^(D i*n+d i)) along (𝓝 ((A:ℂ)^n*C)) := by
  have t := (h.ofReal.zpow₀ n (Or.inl (by exact_mod_cast hA.ne'))).mul e.ofReal
  refine t.congr' (.of_forall fun i => ?_)
  have h0 : (a i:ℂ) ≠ 0 := by exact_mod_cast (ha i).ne'
  dsimp only
  rw [zpow_add₀ h0,zpow_mul,Complex.ofReal_zpow,Complex.ofReal_zpow]

theorem limit_flow {D d : ℕ → ℤ} {a b : ℕ → ℝ} {A B : ℝ} {j : ℤ}
    {X : ℕ → Track} {x : Track}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : 0 < A) (hB : 0 < B)
    (hx : Tendsto (fun i => a i ^ D i) along (𝓝 A))
    (hy : Tendsto (fun i => b i ^ D i) along (𝓝 B))
    (h1 : Tendsto (fun i => a i ^ d i) along (𝓝 (A^j)))
    (h2 : Tendsto (fun i => b i ^ d i) along (𝓝 (B^j)))
    (h : Converging X x) (hf : ∀ᶠ i in along, Flow (a i) (b i) (D i) (d i) (X i)) :
    Flow A B 1 j x := by
  refine ⟨fun n => ?_,fun n => ?_,fun k hk m => le_of_tendsto (h k hk m).norm
    (hf.mono fun i hi => hi.bound k hk m)⟩
  · have t := power_converges hx hA h1 ha n
    rw [Complex.ofReal_zpow,← zpow_add₀ (by exact_mod_cast hA.ne' : (A:ℂ) ≠ 0)] at t
    rw [one_mul]
    exact tendsto_nhds_unique_of_eventuallyEq (h 0 (by decide) n) (t.mul (h 1 (by decide) n))
      (hf.mono fun i hi => hi.first n)
  have t := power_converges hy hB h2 hb (n-1)
  rw [Complex.ofReal_zpow,← zpow_add₀ (by exact_mod_cast hB.ne' : (B:ℂ) ≠ 0)] at t
  rw [show 1*n+j-1 = n-1+j by ring]
  refine tendsto_nhds_unique_of_eventuallyEq (h 1 (by decide) n) (t.mul (h 2 (by decide) n)) ?_
  filter_upwards [hf] with i hi
  rw [hi.last,show D i*n+d i-D i = D i*(n-1)+d i by ring]

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box

structure Adjacent (V : ℕ → Trio) : Prop where
  diff : ∀ᶠ i in along, (V i).p ≠ (V i).D ∧ (V i).q ≠ (V i).D
  left : Ratio (fun i => (V i).D) (fun i => (V i).p)
  right : Ratio (fun i => (V i).D) (fun i => (V i).q)
  lower : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in along, ε ≤ (V i).x ∧ ε ≤ (V i).y

namespace Adjacent
variable {V : ℕ → Trio} (h : Adjacent V)

theorem flip (h : Adjacent V) : Adjacent (fun i => (V i).flip) := by
  obtain ⟨ε,hε,hl⟩ := h.lower
  exact ⟨h.diff.mono fun _ hi => hi.symm,h.right,h.left,ε,hε,hl.mono fun _ hi => hi.symm⟩

theorem ordered {A B : ℝ} {F Y : Track} (h : Adjacent V)
    (hA : 0 < A) (hB : 0 < B) (ho : A ≤ B) (hB' : B ≤ 1)
    (hx : Tendsto (fun i => (V i).x) along (𝓝 A))
    (hy : Tendsto (fun i => (V i).y) along (𝓝 B))
    (hf : Converging (fun i => (V i).f) F)
    (hu : Converging (fun i => (V i).g (V i).p) Y) : False := by
  have hpa := ratio_power (fun i => (V i).hD) (fun i => (V i).ha) hA hx h.left
  have hpb := ratio_power (fun i => (V i).hD) (fun i => (V i).hb) hB hy h.left
  have hqa := ratio_power (fun i => (V i).hD) (fun i => (V i).ha) hA hx h.right
  have hqb := ratio_power (fun i => (V i).hD) (fun i => (V i).hb) hB hy h.right
  have hE : A^2+B^2 ≤ c₀^2-2 := le_of_tendsto ((hpa.pow 2).add (hqb.pow 2))
    (.of_forall fun i => (V i).power)
  have hz := two_unit hA.le (ho.trans hB') hB.le hB'
  have hb : domainS.Allows (two A B) := ⟨hE,fun _ => ho,by simp [domainS]⟩
  have hf0 : F 0 0 = 1 := hf.const (by decide) (.of_forall fun i => (V i).f_zero)
  have hf1 : F 2 1 = 1 := hf.const (by decide) (.of_forall fun i => (V i).f_one)
  have hu0 : Y 0 0 = 1 := hu.const (by decide) (.of_forall fun i => (V i).g_zero _)
  have fm : Movement A B 1 0 F :=
    limit_move hx hy hf (.of_forall fun i => (V i).f_move)
  have ym : Movement A B 1 (-1) Y := by
    have h1 : Tendsto (fun i => (V i).a^(-(V i).p)) along (𝓝 (A^(-1:ℤ))) := by
      simpa only [zpow_neg,zpow_one] using hpa.inv₀ hA.ne'
    have h2 : Tendsto (fun i => (V i).b^(-(V i).p)) along (𝓝 (B^(-1:ℤ))) := by
      simpa only [zpow_neg,zpow_one] using hpb.inv₀ hB.ne'
    exact (limit_flow (fun i => (V i).ha) (fun i => (V i).hb) hA hB
      (D := fun i => (V i).D) (d := fun i => -(V i).p) (j := -1)
      hx hy h1 h2 hu (.of_forall fun i => (V i).g_flow le_rfl)).moves hA hB
  have hl := ratio_large (fun i => (V i).hD) h.left
  have hr := ratio_large (fun i => (V i).hD) h.right
  have cases' : (∀ᶠ i in along, (V i).D ∣ (V i).p+(V i).q) ∨
      ∀ᶠ i in along, ¬ (V i).D ∣ (V i).p+(V i).q :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => Classical.em _)
  rcases cases' with hsum|hsum
  · have hfit (k : ℕ) (hk : k < 3) : Fits (gridG.h/5) c₀ (F k) (Y k) (fun _ => 0) := by
      have hbl : Converging (fun _ => blank) blank := fun _ _ _ => tendsto_const_nhds
      refine fits_limit hf hu hbl hk ?_
      filter_upwards [hl,h.diff] with i hi he
      obtain ⟨h1,h2,h3⟩ := near_not_div (V i).hp he.1 hi
      exact (V i).sharp le_rfl h1 h2 (Or.inr (by norm_num [gridG])) (fun _ => h3) hk
    have h3 : ‖Y 2 3‖ = 1 := by
      refine tendsto_nhds_unique_of_eventuallyEq (hu 2 (by decide) 3).norm tendsto_const_nhds ?_
      filter_upwards [hl,hr,hsum] with i hi hj hk
      have he := near_sum (V i).hD hi hj hk
      exact (V i).g_anchor 3 (by omega)
    exact regular_pair (A := gridG) (U := taperG) (h := 1) (r := 1) (j := 1)
      (n := 3) closedG (by decide) (by decide) (by decide) hz hb hfit fm ym hf0 hf1 hu0 h3
  obtain ⟨Z,hw⟩ := choose_track (X := fun i => (V i).h (V i).q)
    (.of_forall fun i _ hk => (V i).h_bdd le_rfl hk)
  have hfit (k : ℕ) (hk : k < 3) : Fits (gridS.h/5) c₀ (F k) (Y k) (Z k) := by
    rw [show (gridS.h:ℝ)/5=0 by norm_num [gridS]]
    refine fits_limit hf hu hw hk ?_
    filter_upwards [hl,hr,h.diff,hsum] with i hi hj he hs
    exact (V i).distinct le_rfl le_rfl (near_not_div (V i).hp he.1 hi).1
      (near_not_div (V i).hq he.2 hj).1 hs hk
  have h1 : Tendsto (fun i => (V i).a^((V i).D+(V i).q)) along (𝓝 (A^(2:ℤ))) := by
    rw [show A^(2:ℤ) = A*A by norm_num [sq]]
    refine (hx.mul hqa).congr' (.of_forall fun i => ?_)
    exact (zpow_add₀ (V i).ha.ne' _ _).symm
  have h2 : Tendsto (fun i => (V i).b^((V i).D+(V i).q)) along (𝓝 (B^(2:ℤ))) := by
    rw [show B^(2:ℤ) = B*B by norm_num [sq]]
    refine (hy.mul hqb).congr' (.of_forall fun i => ?_)
    exact (zpow_add₀ (V i).hb.ne' _ _).symm
  have zm : Movement A B 1 2 Z :=
    (limit_flow (fun i => (V i).ha) (fun i => (V i).hb) hA hB
      (D := fun i => (V i).D) (d := fun i => (V i).D+(V i).q) (j := 2)
      hx hy h1 h2 hw (.of_forall fun i => (V i).h_flow le_rfl)).moves hA hB
  exact regular_triple (A := gridS) (U := taperS) closedS (by decide) hz hb hfit fm ym zm
    hf0 hf1 hu0 (hw.const (by decide) (.of_forall fun i => (V i).h_zero _))

theorem no_order (h : Adjacent V) (ho : ∀ᶠ i in along, (V i).x ≤ (V i).y) : False := by
  obtain ⟨ε,hε,hε'⟩ := h.lower
  obtain ⟨A,_,_,hx⟩ := choose_real (a := fun i => (V i).x)
    (.of_forall fun i => ⟨(V i).unit_x.1.le,(V i).unit_x.2⟩)
  obtain ⟨B,_,hb,hy⟩ := choose_real (a := fun i => (V i).y)
    (.of_forall fun i => ⟨(V i).unit_y.1.le,(V i).unit_y.2⟩)
  obtain ⟨F,hf⟩ := choose_track (X := fun i => (V i).f)
    (.of_forall fun i _ hk => (V i).f_bdd hk)
  obtain ⟨Y,hu⟩ := choose_track (X := fun i => (V i).g (V i).p)
    (.of_forall fun i _ hk => (V i).g_bdd le_rfl hk)
  have hA := hε.trans_le (ge_of_tendsto hx (hε'.mono fun _ hi => hi.1))
  have hAB := le_of_tendsto_of_tendsto hx hy ho
  exact h.ordered hA (hA.trans_le hAB) hAB hb hx hy hf hu

theorem impossible (h : Adjacent V) : False := by
  have he : (∀ᶠ i in along, (V i).x ≤ (V i).y) ∨ ∀ᶠ i in along, (V i).y ≤ (V i).x :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)
  exact he.elim h.no_order h.flip.no_order

end Adjacent
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem Trio.expand {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Trio, T.p < T.D → T.D < T.q →
      ε ≤ T.a^T.p → ε ≤ T.y → (1+δ)*(T.p:ℝ) ≤ T.q := by
  by_contra! h
  let d (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose V hv using fun i => h (d i) (by unfold d; positivity)
  have hbound (i : ℕ) :
      1-d i ≤ ((V i).p:ℝ)/(V i).D ∧ ((V i).q:ℝ)/(V i).D ≤ 1+d i := by
    have hp : ((V i).p:ℝ) < (V i).D := by exact_mod_cast (hv i).1
    have hq : ((V i).D:ℝ) < (V i).q := by exact_mod_cast (hv i).2.1
    have hD : (0:ℝ) < (V i).D := by exact_mod_cast (V i).hD
    have hf := (hv i).2.2.2.2
    have he : 0 ≤ d i := by unfold d; positivity
    rw [le_div_iff₀ hD,div_le_iff₀ hD]
    constructor <;> nlinarith only [hp,hq,hf,mul_le_mul_of_nonneg_left hp.le he,mul_lt_mul_of_pos_left hp (show 0 < 1+d i by linarith)]
  have hratio (x : ℕ → ℤ) (hx : ∀ i, (V i).p ≤ x i ∧ x i ≤ (V i).q) :
      Ratio (fun i => (V i).D) x := by
    have h1 : Tendsto (fun i => 1-d i) along (𝓝 1) := by
      simpa using ((hd.mono_left along_top).const_sub 1)
    have h2 : Tendsto (fun i => 1+d i) along (𝓝 1) := by
      simpa using ((hd.mono_left along_top).const_add 1)
    have hpos (i : ℕ) : 0 ≤ ((V i).D:ℝ) := by exact_mod_cast (V i).hD.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
      (fun i => (hbound i).1.trans (div_le_div_of_nonneg_right
        (Int.cast_le.mpr (hx i).1) (hpos i)))
      (fun i => (div_le_div_of_nonneg_right (Int.cast_le.mpr (hx i).2) (hpos i)).trans
        (hbound i).2)
  refine Adjacent.impossible (V := V) ⟨.of_forall (fun i => ⟨(hv i).1.ne,(hv i).2.1.ne'⟩),
    hratio _ (fun i => ⟨le_rfl,((hv i).1.trans (hv i).2.1).le⟩),
    hratio _ (fun i => ⟨((hv i).1.trans (hv i).2.1).le,le_rfl⟩),
    min (ε^2) ε,lt_min (by positivity) hε,?_⟩
  filter_upwards [(hd.mono_left along_top).eventually_lt_const (show (0:ℝ) < 1 by norm_num)]
    with i hi
  obtain ⟨_,hq,hx,hy,hf⟩ := hv i
  have hp : (0:ℝ) < (V i).p := by exact_mod_cast (V i).hp
  have hm : (V i).D ≤ (V i).p+(V i).p := by
    have hq' : ((V i).D:ℝ) < (V i).q := by exact_mod_cast hq
    exact_mod_cast (show ((V i).D:ℝ) ≤ (V i).p+(V i).p by
      nlinarith only [hq',hf,mul_lt_mul_of_pos_right hi hp])
  refine ⟨(min_le_left _ _).trans ((pow_le_pow_left₀ hε.le hx 2).trans ?_),
    (min_le_right _ _).trans hy⟩
  rw [sq,← zpow_add₀ (V i).ha.ne']
  exact zpow_le_zpow_right_of_le_one₀ (V i).ha (V i).la.le hm

theorem radius_log {r s ε : ℝ} {D : ℕ} (hr : 0 < r) (hs : 0 < s) (hD : 0 < D)
    (hε : 0 < ε) (h : ε ≤ (r/s)^D) :
    Real.log s - Real.log r ≤ -Real.log ε / D := by
  have he := Real.log_le_log hε h
  rw [Real.log_pow,Real.log_div hr.ne' hs.ne'] at he
  rw [le_div_iff₀ (by exact_mod_cast hD : (0:ℝ)<D)]
  linarith

theorem save_two {P Q δ M : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hδ : 0 < δ)
    (hM : 0 ≤ M) (h : (1+δ)*P ≤ Q) :
    M/P + (M*(1+δ)/δ)/Q ≤ (M*(1+δ)/δ)/P := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hM]

namespace Profile
variable (P : Profile)

def spacing (j : ℕ) := (P.rad j / P.rad (j+1)) ^ (P.gap j)

theorem rising_spacing (h : P.Rising) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ j in atTop, ε ≤ P.spacing j := by
  obtain ⟨ε,hε,he⟩ := Trio.scale_lower
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine ⟨min 1 ε,lt_min one_pos hε,min_le_left _ _,eventually_atTop.mpr ⟨n+1,?_⟩⟩
  rintro (_|j) hj
  · omega
  have ht := he (P.trio j) (by
    change (P.gap j:ℤ) < P.gap (j+1)
    exact_mod_cast hn j (by omega))
  change ε ≤ (P.rad (j+1)/P.rad (j+2))^((P.gap (j+1):ℕ):ℤ) at ht
  rw [zpow_natCast] at ht
  exact (min_le_right _ _).trans ht

theorem rising_growth (h : P.Rising) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, (1+δ)*(P.gap j:ℝ) ≤ P.gap (j+2) := by
  obtain ⟨ε,hε,_,hs⟩ := P.rising_spacing h
  obtain ⟨δ,hδ,he⟩ := Trio.expand hε
  refine ⟨δ,hδ,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp hs
  filter_upwards [h,eventually_ge_atTop n] with j hj hj'
  have ht := he (P.trio j) (by
    change (P.gap j:ℤ) < P.gap (j+1)
    exact_mod_cast hj) (by
    change (P.gap (j+1):ℤ) < P.gap (j+2)
    exact_mod_cast P.leads _ hj) (by
    change ε ≤ (P.rad j/P.rad (j+1))^((P.gap j:ℕ):ℤ)
    rw [zpow_natCast]
    exact hn j hj') (by
    change ε ≤ (P.rad (j+1)/P.rad (j+2))^((P.gap (j+1):ℕ):ℤ)
    rw [zpow_natCast]
    exact hn _ (by omega))
  change (1+δ)*((P.gap j:ℤ):ℝ) ≤ ((P.gap (j+2):ℤ):ℝ) at ht
  simpa only [Int.cast_natCast] using ht

theorem stabilized : P.Level := by
  rcases P.dichotomy with h|h
  · obtain ⟨ε,hε,he,hs⟩ := P.rising_spacing h
    obtain ⟨δ,hδ,hg⟩ := P.rising_growth h
    let M := -Real.log ε
    let C := M*(1+δ)/δ
    have hM : 0 ≤ M := neg_nonneg.mpr (Real.log_nonpos hε.le he)
    have hC : 0 ≤ C := by unfold C; positivity
    let Z (j : ℕ) := Real.log (P.rad j) + C/P.gap j + C/P.gap (j+1)
    have hp (j : ℕ) : (0:ℝ) < P.gap j := by exact_mod_cast P.gap_pos j
    have hdec : ∀ᶠ j in atTop, Z (j+1) ≤ Z j := by
      filter_upwards [hs,hg] with j hj hk
      have h1 := radius_log (P.rad_pos j) (P.rad_pos (j+1)) (P.gap_pos j) hε hj
      have h2 := save_two (hp j) (hp (j+2)) hδ hM hk
      change Real.log (P.rad (j+1)) - Real.log (P.rad j) ≤ M/P.gap j at h1
      change M/P.gap j + C/P.gap (j+2) ≤ C/P.gap j at h2
      unfold Z
      linarith only [h1,h2]
    obtain ⟨n,hn⟩ := eventually_atTop.mp hdec
    have hs' (j : ℕ) (hj : n ≤ j) : Z j ≤ Z n := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (hn _ hj).trans ih
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop n).and
      ((Real.tendsto_log_atTop.comp P.rad_unbounded).eventually (eventually_gt_atTop (Z n)))).exists
    have hle : Real.log (P.rad j) ≤ Z j :=
      (le_add_of_nonneg_right (div_nonneg hC (hp j).le)).trans
        (le_add_of_nonneg_right (div_nonneg hC (hp (j+1)).le))
    exact False.elim (hj'.not_ge (hle.trans (hs' j hj)))
  exact h

end Profile
end MaxTerm513
end
