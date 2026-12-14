import Conjectures.Tfc.Tf052.Prior45CollisionOrth

open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Set Topology TF45

namespace TF52

variable {N : ℕ} {f g d : ℕ → Profile N} {u h : Profile N} {s : ℕ → ℝ}

theorem subMass (hf : Strong f u) (hg : Strong g u)
    (hm : ∀ i, MemLp (f i) 2 volume) (hn : ∀ i, MemLp (g i) 2 volume) :
    Tendsto (fun i => massL2 (f i-g i)) atTop (𝓝 0) := by
  have ht := (hf.lim.const_mul 2).add (hg.lim.const_mul 2)
  rw [mul_zero,add_zero] at ht
  apply squeeze_zero (fun i => massL2_nonneg _) _ ht
  intro i
  simpa only [sub_sub_sub_cancel_right] using
    massL2_sub_le_twice ((hm i).sub hf.mem) ((hn i).sub hg.mem)

theorem scaleZero (hf : Strong f u) (hg : Strong g u)
    (hm : ∀ i, MemLp (f i) 2 volume) (hn : ∀ i, MemLp (g i) 2 volume)
    (nd : ∀ i, massL2 (d i)=1) (hs : ∀ i, 0 < s i)
    (he : ∀ i x, s i*d i x=f i x-g i x) : Tendsto s atTop (𝓝 0) := by
  have ht := (subMass hf hg hm hn).sqrt
  rw [Real.sqrt_zero] at ht
  apply ht.congr
  intro i
  have e : P2Mass.amplitude (s i) (d i) = f i-g i := funext (he i)
  rw [←e,P2Mass.massL2_amplitude,nd,mul_one,Real.sqrt_sq (hs i).le]

theorem orth (hf : Strong f u) (hg : Strong g u) (hd : Strong d h)
    (hm : ∀ i, MemLp (f i) 2 volume) (hn : ∀ i, MemLp (g i) 2 volume)
    (hk : ∀ i, MemLp (d i) 2 volume) (nf : ∀ i, massL2 (f i)=1)
    (ng : ∀ i, massL2 (g i)=1) (nd : ∀ i, massL2 (d i)=1)
    (hs : ∀ i, 0 < s i) (he : ∀ i x, s i*d i x=f i x-g i x) :
    (∫ x, u x*h x)=0 := by
  have ht := (scaleZero hf hg hm hn nd hs he).div_const 2
  rw [zero_div] at ht
  have hlim : Tendsto (fun i => ∫ x, f i x*d i x) atTop (𝓝 0) := by
    apply ht.congr
    intro i
    have e := massPoly (hm i) (hk i) 1 (-(s i))
    have eg : (fun x => 1*f i x + -(s i)*d i x) = g i := by
      funext x
      rw [one_mul,neg_mul,he]
      ring
    rw [eg,nf,ng,nd] at e
    apply mul_left_cancel₀ (hs i).ne'
    linarith only [e]
  have hl := hlim.sub (strongPair hf.mem hk hd)
  have hzero : Tendsto (fun i => (∫ x, f i x*d i x)-(∫ x, u x*d i x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb := hf.lim.sqrt
    rw [Real.sqrt_zero] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hb
    rw [Real.norm_eq_abs,← integral_sub (f:=fun x=>f i x*d i x) (g:=fun x=>u x*d i x)
      ((hm i).integrable_mul (hk i)) (hf.mem.integrable_mul (hk i))]
    simp only [←sub_mul]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have hsq := Weak.square_pair_bound ((hm i).sub hf.mem) (hk i)
    rw [nd,mul_one] at hsq
    exact hsq
  exact (sub_eq_zero.mp (tendsto_nhds_unique hl hzero)).symm

end TF52
