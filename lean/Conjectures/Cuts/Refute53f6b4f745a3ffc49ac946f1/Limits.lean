import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Triples

/-!
A common ultrafilter gives simultaneous limits of all bounded
coefficients. Each test uses only finitely many of them, so its
inequality passes to the limit.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

abbrev along : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

theorem along_top : along ≤ atTop := Ultrafilter.of_le _

theorem choose_real {a : ℕ → ℝ} (h : ∀ᶠ i in along, 0 ≤ a i ∧ a i ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Tendsto a along (𝓝 x) := by
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hm : Set.Icc (0:ℝ) 1 ∈ Ultrafilter.map a V := h
  obtain ⟨x,⟨hx,hx'⟩,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x,hx,hx',ht⟩

theorem choose_complex {a : ℕ → ℂ} (h : ∀ᶠ i in along, ‖a i‖ ≤ 1) :
    ∃ x : ℂ, Tendsto a along (𝓝 x) := by
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hm : Metric.closedBall (0:ℂ) 1 ∈ Ultrafilter.map a V := by
    change ∀ᶠ i in along, a i ∈ Metric.closedBall (0:ℂ) 1
    simpa [Metric.mem_closedBall] using h
  obtain ⟨x,_,ht⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds' _ hm
  exact ⟨x,ht⟩

def Converging (X : ℕ → Track) (x : Track) :=
  ∀ k < 3, ∀ n, Tendsto (fun i => X i k n) along (𝓝 (x k n))

def Limited (X : ℕ → Track) :=
  ∀ᶠ i in along, ∀ k < 3, ∀ n, ‖X i k n‖ ≤ 1

theorem choose_track {X : ℕ → Track} (h : Limited X) : ∃ x : Track, Converging X x := by
  have hh (k : ℕ) (n : ℤ) : ∃ y : ℂ, k < 3 → Tendsto (fun i => X i k n) along (𝓝 y) := by
    by_cases hk : k < 3
    · obtain ⟨y,hy⟩ := choose_complex (a := fun i => X i k n) (h.mono fun _ hi => hi k hk n)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun he => False.elim (hk he)⟩
  choose x hx using hh
  exact ⟨x,fun k hk n => hx k n hk⟩

theorem Converging.bdd {X : ℕ → Track} {x : Track}
    (hx : Converging X x) (h : Limited X) (k : ℕ) (hk : k < 3) (n : ℤ) :
    ‖x k n‖ ≤ 1 :=
  le_of_tendsto (hx k hk n).norm (h.mono fun _ hi => hi k hk n)

theorem Converging.const {X : ℕ → Track} {x : Track} (hx : Converging X x)
    {k : ℕ} (hk : k < 3) {n : ℤ} {v : ℂ} (h : ∀ᶠ i in along, X i k n = v) :
    x k n = v := tendsto_nhds_unique_of_eventuallyEq (hx k hk n) tendsto_const_nhds h

theorem Converging.view {X : ℕ → Track} {x : Track} (hx : Converging X x)
    {k : ℕ} (hk : k < 3) (W : Window) (z : ℂ) :
    Tendsto (fun i => W.view (X i k) z) along (𝓝 (W.view (x k) z)) := by
  unfold Window.view
  exact tendsto_finsetSum _ (fun n _ => tendsto_const_nhds.mul (hx k hk n))

theorem fits_limit {X Y Z : ℕ → Track} {x y z : Track} {η : ℝ}
    (hx : Converging X x) (hy : Converging Y y) (hz : Converging Z z)
    {k : ℕ} (hk : k < 3) (hf : ∀ᶠ i in along, Fits η c₀ (X i k) (Y i k) (Z i k)) :
    Fits η c₀ (x k) (y k) (z k) := by
  intro W w hw p q r t ht hb R hR
  apply le_of_tendsto (tendsto_const_nhds.mul
    (Complex.continuous_re.continuousAt.tendsto.comp
    ((((hx.view hk W w).mul_const (conj p)).add ((hy.view hk W w).mul_const (conj q))).add
      ((hz.view hk W w).mul_const (conj r)))))
  exact hf.mono fun _ hh => hh W w hw p q r t ht hb R hR

theorem limit_move {a b : ℕ → ℝ} {A B : ℝ} {h d : ℤ} {X : ℕ → Track} {x : Track}
    (ha : Tendsto a along (𝓝 A)) (hb : Tendsto b along (𝓝 B)) (hx : Converging X x)
    (hf : ∀ᶠ i in along, Movement (a i) (b i) h d (X i)) :
    Movement A B h d x := by
  intro n
  have s0 := hx 0 (by decide) n
  have s1 := hx 1 (by decide) n
  have s2 := hx 2 (by decide) n
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_,fun he => ?_,
    fun k hk => le_of_tendsto (hx k hk n).norm (hf.mono fun _ hi => (hi n).2.2.2.2 k hk)⟩
  · exact tendsto_nhds_unique_of_eventuallyEq s0 ((ha.ofReal.pow _).mul s1)
      (hf.mono fun _ hi => (hi n).1 he)
  · exact tendsto_nhds_unique_of_eventuallyEq s1 ((ha.ofReal.pow _).mul s0)
      (hf.mono fun _ hi => (hi n).2.1 he)
  · exact tendsto_nhds_unique_of_eventuallyEq s1 ((hb.ofReal.pow _).mul s2)
      (hf.mono fun _ hi => (hi n).2.2.1 he)
  exact tendsto_nhds_unique_of_eventuallyEq s2 ((hb.ofReal.pow _).mul s1)
    (hf.mono fun _ hi => (hi n).2.2.2.1 he)

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def pulse (m : ℤ) (c : ℂ) (i : ℤ) := if i = m then c else 0

theorem pulse_spectral (m : ℤ) (c : ℂ) : spectral (pulse m c) ‖c‖ := by
  intro s
  filter_upwards [eventually_gt_atTop (s.sup (fun i => (m-i).natAbs))] with L hL
  intro w hw
  have h : 0 < L := Nat.zero_lt_of_lt hL
  have hu (k : ℕ) : ‖w^k‖ = 1 := by rw [norm_pow,hw.norm'_eq_one h.ne',one_pow]
  refine ⟨fun k => c*(w^k)^m,fun k => ?_,fun i hi => ?_⟩
  · simp [norm_zpow,hu]
  have hh : (m-i).natAbs < L :=
    lt_of_le_of_lt (le_sup (f := fun j => (m-j).natAbs) hi) hL
  have he (k : ℕ) : c * (w^k)^m * (w^k)^(-i) = c*(w^k)^(m-i) := by
    rw [mul_assoc,← zpow_add₀ (unit_ne (hu k)),sub_eq_add_neg]
  simp only [he,avg_mul,avg_char hw h hh,pulse,sub_eq_zero]
  split <;> rename_i hi' <;> simp [hi',Ne.symm]

theorem view_pulse (W : Window) {z : ℂ} (hz : ‖z‖ = 1) (m : ℤ) (c : ℂ) :
    ‖W.view (pulse m c) z‖^2 ≤ ‖c‖^2 := by
  have h := (pulse_spectral m c).energy (by decide : (0:ℤ) < 1)
    (fun _ : Fin 1 => 0) (by intro i j h; exact (h (Subsingleton.elim i j)).elim)
    (norm_nonneg _) W hz
  simpa [Window.view,Window.smooth] using h

def reset (d : ℤ) (X : Track) (k : ℕ) : ℤ → ℂ :=
  if k = 0 then pulse (-d) (X 1 (-d)) else X k

def blank : Track := fun _ _ => 0

def insert : Track := fun k => if k = 0 then pulse 0 1 else fun _ => 0

theorem Movement.reset_first {b : ℝ} {d : ℤ} {X : Track} (h : Movement 0 b 1 d X) :
    Movement 0 b 1 d (reset d X) := by
  intro n
  obtain ⟨h0,h1,h2,h3,h4⟩ := h n
  simp only [one_mul] at h0 h1 h2 h3 ⊢
  refine ⟨fun hn => ?_,fun hn => ?_,h2,h3,fun k hk => ?_⟩
  · by_cases he : n = -d
    · subst n; simp [reset,pulse]
    have ht : (n+d).toNat ≠ 0 := by omega
    simp [reset,pulse,he,zero_pow ht]
  · by_cases he : n = -d
    · subst n; simp [reset,pulse]
    have ht : (-(n+d)).toNat ≠ 0 := by omega
    rw [reset,ite_eq_right (by decide),h1 hn]
    simp only [Complex.ofReal_zero,zero_pow ht,zero_mul]
  rw [reset]
  split
  · unfold pulse
    split
    · exact (h _).2.2.2.2 _ (by decide)
    · simp
  exact h4 k hk

theorem insert_moves (b : ℝ) : Movement 0 b 1 (-1) insert := by
  intro n
  simp only [insert,one_mul,↓reduceIte,one_ne_zero,OfNat.ofNat_ne_zero,mul_zero]
  refine ⟨fun hn => ?_,fun hn => ?_,fun _ => trivial,fun _ => trivial,fun k _ => ?_⟩
  · simp [pulse,show n ≠ 0 by omega]
  · by_cases he : n = 0
    · subst n; norm_num
    simp [pulse,he]
  split_ifs <;> simp [pulse]
  split <;> simp

theorem insert_fits {X Y : Track} (hx : X 1 0 = 1) (hy : 2+‖Y 1 (-2)‖^2 ≤ c₀^2) :
    Fits 0 c₀ (reset 0 X 0) (insert 0) (reset 2 Y 0) := by
  intro W z hz
  apply weak.tested cap_pos.le
  norm_num [reset,insert,hx,weak]
  have h1 := view_pulse W hz 0 1
  rw [norm_one,one_pow] at h1
  linarith only [h1,view_pulse W hz (-2) (Y 1 (-2)),hy]

theorem insert_fits_rest {x z : ℤ → ℂ} (h : Fits 0 c₀ x z (fun _ => 0)) :
    Fits 0 c₀ x (fun _ => 0) z := by
  intro W w hw p q r t ht htb R hR
  have h1 := h W w hw p r q t ht htb R hR
  rw [ht rfl] at h1 ⊢
  simp only [quad,zero_mul,sub_zero,Window.view_zero,add_zero] at h1 ⊢
  rw [add_right_comm (‖p‖^2) (‖q‖^2)]
  exact h1

end MaxTerm513
end
