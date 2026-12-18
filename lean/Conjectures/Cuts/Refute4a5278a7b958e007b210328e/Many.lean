import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ManyShell
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Uniform
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Band

open Filter Set Real MeasureTheory
noncomputable section
namespace Shift18

namespace Many

private theorem cap_center {N K j : ℕ}
    (hN : 100 ≤ N) (hk : 100*N ≤ K) (hj : 5 ≤ j) (hj' : (j:ℝ) ≤ N) :
    j ∈ Finset.Icc 1 (K-2) ∧ base K+20 ≤ center K j ∧ center K j ≤ base K+(K:ℝ)/10 := by
  have h₁ : j ≤ N := by exact_mod_cast hj'
  refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩
  · unfold center
    have h₂ : (5:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [a_bounds.1]
  · unfold center
    have h₂ : (100:ℝ) ≤ N := by exact_mod_cast hN
    have h₃ : 100*(N:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left a_bounds.2 (show 0 ≤ (j:ℝ)+1/2 by positivity)]

private theorem cap_shell {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ s t y : ℝ, s ∈ Icc (N:ℝ) (N+δ/2*N) →
      t ∈ Icc s (s+q N) → |y-t| ≤ 1/q N^90 → |y-N| ≤ δ*N := by
  filter_upwards [Shell.q_large.eventually (eventually_ge_atTop 2),
    Shell.q_large.eventually (eventually_ge_atTop (4/δ)), eventually_ge_atTop 100] with N hq hq' hN
  have hp : 1 ≤ q N := by linarith
  have hc := pow_le_pow_right₀ hp (show (2:ℕ) ≤ 100 by decide)
  rw [Shell.q_power hN] at hc
  have hnp : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hb : q N^2 ≤ (N:ℝ) :=
    hc.trans (by linarith [Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by linarith)])
  have hqδ : 4*q N ≤ δ*N := by
    have h := (div_le_iff₀ hd).mp hq'
    nlinarith [mul_le_mul_of_nonneg_left hb hd.le, mul_le_mul_of_nonneg_left h
      (show 0 ≤ q N by linarith)]
  intro s t y hs ht hy
  have hv : |y-t| ≤ 1 := hy.trans (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hp) |>.trans (by norm_num))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith [hs.1,ht.1], by linarith [hs.2,ht.2]⟩

private theorem cap_card {B : ℝ} {N K : ℕ} (hN : 100 ≤ N)
    (hk : N ≤ K) (hK : (K:ℝ) ≤ B*N)
    (hq : 1 ≤ q N) (hq' : B ≤ q N) {U : Finset ℕ}
    (hc : (N:ℝ) ≤ U.card*q N^94) : (K:ℝ) ≤ U.card*(q K)^96 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : q N ≤ q K := by
    unfold q
    apply Real.rpow_le_rpow
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    · exact Real.log_le_log hn (by exact_mod_cast hk)
    · norm_num
  calc
    _ ≤ q N * (N:ℝ) := hK.trans (mul_le_mul_of_nonneg_right hq' hn.le)
    _ ≤ q N * (U.card*q N^94) := mul_le_mul_of_nonneg_left hc (by linarith)
    _ = (U.card:ℝ)*q N^95 := by rw [show (95:ℕ) = 94+1 from rfl,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (show (95:ℕ) ≤ 96 by decide)).trans
      (pow_le_pow_left₀ (show 0 ≤ q N by linarith) hm _)) (by positivity)

end Many

open Many

set_option maxHeartbeats 500000 in
theorem many (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (hq : Projection G)
    (hs : Scout) (ht : Transfer) (hf : Qualify G) :
    ∃ d : ℝ, 0 < d ∧ ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ (S : Finset ℕ) (r : ℝ),
      (K:ℝ) ≤ S.card*(q K)^96 ∧
        (∀ j ∈ S, j ∈ Finset.Icc 1 (K-2) ∧
          let c := center K j
          let y := r+(j:ℝ)*a
          okay G K c y ∧
            IntegrableOn (fun σ : ℝ => T (l G K) (σ/Real.log K) (actual G K c y σ)) seg ∧
              d*Real.log K ≤ ‖∫ σ in seg, e (4*σ)* T (l G K) (σ/Real.log K)
                (actual G K c y σ)‖) := by
  classical
  obtain ⟨x,hx,hx',hx₀⟩ := detuning
  let n := ⌈10/x⌉₊
  obtain ⟨m,_,hsc⟩ := hs x n hx hx'
  let I := ↥(Finset.Icc (n+1) m)
  let u (i : I) : ℝ := (i.val:ℝ)*x
  have hu (i : ℕ) (h : i ∈ Finset.Icc (n+1) m) : 10 ≤ (i:ℝ)*x := by
    have h₀ : n ≤ i := by have := (Finset.mem_Icc.mp h).1; omega
    exact (div_le_iff₀ hx).mp ((Nat.le_ceil _).trans (by exact_mod_cast h₀))
  have hw (i : I) : wave (fun _ => 1) 0 (-2*u i) ≠ 0 := by
    have ht := (Finset.mem_Icc.mp i.property).1
    simpa only [u,mul_assoc] using hx₀ i.val (by omega)
  choose b₀ hb₀ hh using fun i : I => hq (u i) (hw i)
  let E := insert 1 (Finset.univ.image b₀)
  have hE : E.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let b' := E.min' hE
  have hb (i : I) : b' ≤ b₀ i := Finset.min'_le E _ <|
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  have hb' : 0 < b' := by
    have hp : ∀ z ∈ E, 0 < z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · norm_num
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hb₀ i
    exact hp _ (E.min'_mem hE)
  obtain ⟨ε,he,hf'⟩ := hf
  obtain ⟨d,B,δ,hd,hB,hδ,hδ',hall⟩ :=
    tuning_all G hG I u (fun i => hu i.val i.property)
      (min ε b') (lt_min he hb')
  have hT : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Finset.Icc (n+1) m,
      Tuned G N (scale N (i*x)) (i*x) d B δ (min ε b') := by
    filter_upwards [hall] with N h
    exact fun i hi => h ⟨i,hi⟩
  have hsel := Many.select G n m x B δ d (min ε b') hu hB hδ hδ' ht hsc hT
  obtain ⟨K₁,h₁⟩ := eventually_atTop.1 (eventually_all.mpr fun i : I => hh i d hd)
  refine ⟨b',hb',?_⟩
  intro K₀
  obtain ⟨N,hN₀,hN₁,hN,hq₁,hq₂,hcap,hQ,hscale,U,r,i,hi,hc,hS⟩ :=
    ((eventually_ge_atTop K₀).and ((eventually_ge_atTop K₁).and
      ((eventually_ge_atTop 100).and ((Shell.q_large.eventually (eventually_ge_atTop 1)).and
        ((Shell.q_large.eventually (eventually_ge_atTop B)).and
          ((cap_shell hδ).and ((hf' B d hB hd).and (hT.and hsel)))))))).exists
  let p : I := ⟨i,hi⟩
  let K := scale N (i*x)
  obtain ⟨hNK,hK,hL,hL',hw'⟩ := hscale i hi
  have hK' : N ≤ K := (show N ≤ 100*N by omega).trans hNK
  have hlog : 0 ≤ Real.log K :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  refine ⟨K,hN₀.trans hK',U,r,cap_card hN hK' hK hq₁ hq₂ hc,?_⟩
  intro j hj
  let y := r+(j:ℝ)*a
  let c := center K j
  obtain ⟨hj₁,hj₂,s,t,hpick,hy⟩ := hS j hj
  obtain ⟨hs₀,hp₀,hs₁,ht₀,hM,hw₀⟩ := hpick
  obtain ⟨hj₃,hc₁,hc₂⟩ := cap_center hN hNK hj₁ hj₂
  have hc₀ : base K ≤ c := (show base K ≤ base K+20 by linarith only).trans hc₁
  obtain ⟨hy₀,hy₁,hy₂,hy₃,hy₄⟩ := hw' y c (hcap s t y hs₀ ht₀ hy) hc₀ hc₂
  have hsup : s ≤ 3/2*(N:ℝ) := by linarith only [hs₀.2,mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg (α := ℝ) N)]
  have hok := hQ K s t y c (i*x) hK' hK hs₀.1 hsup hp₀ hs₁ ht₀ hM hw₀ hy hy₀ hy₁
    (fun j hj => (hy₄ j hj).trans (min_le_left _ _))
  obtain ⟨hint,hlow⟩ := h₁ K (hN₁.trans hK') p c y hc₁ hc₂ hy₀ hy₁ hy₂ hL hL'
    (hy₃.trans ((min_le_right _ _).trans (hb p))) hok.2
  exact ⟨hj₃,hok,hint,(mul_le_mul_of_nonneg_right (hb p) hlog).trans hlow⟩

end Shift18
