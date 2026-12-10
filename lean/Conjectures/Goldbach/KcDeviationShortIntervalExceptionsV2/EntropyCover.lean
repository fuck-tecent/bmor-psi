import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.EntropySmoothing

open Finset Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

/-- A set carrying half the mass of a high-entropy law on A is large. -/
theorem card_half_mass (X : Law) (hX : total X=1) (A V : Finset ℤ)
    (hs : atoms X ⊆ A) (hv : V ⊆ atoms X) (hm : 1/2 ≤ ∑ a ∈ V, wt X a)
    {L : ℝ} (hent : Real.log A.card-L ≤ entropy X) :
    (A.card:ℝ) ≤ 4*Real.exp (2*L)*V.card := by
  classical
  have hn : V.Nonempty := by by_contra! h; simp [h] at hm; linarith
  have hA := hn.mono (hv.trans hs)
  have hc : 0 < (V.card:ℝ) := by exact_mod_cast hn.card_pos
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  let q (x : ℤ) : ℝ := if x ∈ V then (2*V.card)⁻¹ else (2*A.card)⁻¹
  have hq x : 0 < q x := by dsimp [q]; split_ifs <;> positivity
  have hpart (w : ℝ) : ∑ x ∈ atoms X, (if x ∈ V then w else 0) = V.card*w := by
    rw [← sum_filter,show (atoms X).filter (fun x => x ∈ V) = V by ext; simp; grind]
    simp
  have hqsum : ∑ x ∈ atoms X, q x ≤ 1 := calc
    _ ≤ ∑ x ∈ atoms X, ((2*(A.card:ℝ))⁻¹ + if x ∈ V then (2*(V.card:ℝ))⁻¹ else 0) :=
      sum_le_sum fun x _ => by dsimp only [q]; split_ifs <;> linarith [inv_pos.mpr (show 0 < 2*(A.card:ℝ) by positivity)]
    _ = (atoms X).card*(2*(A.card:ℝ))⁻¹+V.card*(2*(V.card:ℝ))⁻¹ := by rw [sum_add_distrib,hpart]; simp
    _ ≤ A.card*(2*(A.card:ℝ))⁻¹+V.card*(2*(V.card:ℝ))⁻¹ := by gcongr
    _ = 1 := by field_simp; ring
  have hlog x : Real.log (q x) = -(Real.log 2+Real.log A.card) +
      (if x ∈ V then Real.log A.card-Real.log V.card else 0) := by
    dsimp only [q]
    split_ifs <;> rw [Real.log_inv,Real.log_mul (by norm_num) (by positivity)] <;> ring
  have hkl x (hx : x ∈ atoms X) : wt X x*Real.log (q x)-wt X x*Real.log (wt X x) ≤ q x-wt X x := by
    have hp : 0 < wt X x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    have h := Real.log_le_sub_one_of_pos (div_pos (hq x) hp)
    rw [Real.log_div (hq x).ne' hp.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hp.le
    field_simp at h'
    nlinarith
  have hh := sum_le_sum hkl
  rw [sum_sub_distrib,sum_sub_distrib] at hh
  have hcross : ∑ x ∈ atoms X, wt X x*Real.log (q x) =
      -(Real.log 2+Real.log A.card) + (∑ x ∈ V, wt X x)*(Real.log A.card-Real.log V.card) := by
    simp_rw [hlog,mul_add,mul_ite,mul_zero]
    rw [sum_add_distrib,← sum_mul,← sum_filter,show (atoms X).filter (fun x => x ∈ V) = V by ext; simp; grind,← sum_mul]
    change total X * _ + _ = _
    rw [hX,one_mul]
  rw [hcross] at hh
  change _ - _ ≤ _ - total X at hh
  have hd : 0 ≤ Real.log A.card-Real.log V.card :=
    sub_nonneg.mpr (Real.log_le_log hc (by exact_mod_cast card_le_card (hv.trans hs)))
  have hl : Real.log A.card ≤ 2*Real.log 2+2*L+Real.log V.card := by
    unfold entropy at hent
    linarith [mul_le_mul_of_nonneg_right hm hd]
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log ha,Real.exp_add,Real.exp_log hc,Real.exp_add,
    show 2*Real.log 2=Real.log 2+Real.log 2 by ring,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  linarith

/-- The entropy inputs of Appendix B imply the actual integer covering, with
linear logarithmic rank and bounds on both volume and number of translates. -/
theorem cover_from_entropy (A : Finset ℤ) (hA : A.Nonempty) (X Y : Law)
    (hX : total X=1) (hY : total Y=1) (hs : atoms X ⊆ A)
    {ε τ L d K D : ℝ} {m n : ℕ}
    (hdouble : ((A+A).card:ℝ) ≤ K*A.card)
    (hlow : Real.log A.card-L ≤ entropy X)
    (hinc : entropy (X*Y)-entropy Y ≤ 1/32)
    (hent : entropy (Y^m*uniform (-A)) ≤ Real.log A.card+τ)
    (hε : 0 ≤ ε) (hcut : τ+Real.log 2 ≤ 2*m*ε^2)
    (hd : 2 ≤ d) (hD : d ≤ D*Real.log (2*K)) (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8)
    (hbudget : τ+2*L ≤ 81*d*Real.log d) :
    ∃ (r : ℕ) (C : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ) (centers : Finset ℤ),
      (r:ℝ) ≤ (400*D)*Real.log (2*K) ∧ centers ⊆ A ∧
      (centers.card:ℝ) ≤ 4*K*Real.exp (2*L) ∧
      ((ProgressionLine.image C φ).card:ℝ) ≤ 4*A.card*Real.exp τ ∧
      A ⊆ centers + ProgressionLine.image C φ := by
  classical
  let G := spectrum Y ε
  have he : ε ≤ 1/8 := by
    have hg1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hg1) hε,
      mul_nonneg (show 0 ≤ (⌈400*d⌉₊:ℝ)*(2:ℝ)^n by positivity) hε]
  obtain ⟨F,hF,hsize⟩ := entropy_wide Y hY (-A) (by simpa using hA) m
    (show ε^2 ≤ 1 by nlinarith [mul_nonneg (sub_nonneg.mpr he) hε]) hcut (by simpa using hent)
  rw [card_neg] at hsize
  let Q := F.filter (fun k => k ∈ nearSet G ε)
  have hQ (x : ℤ) : x ∈ Q ↔ x ∈ nearSet G ε := by
    simp only [Q,mem_filter,and_iff_right_iff_imp]
    exact fun h => (hF x).mpr (fun ξ => (h ξ).imp fun k hk => hk.trans he)
  obtain ⟨V,hV,hmass,hpair⟩ := entropy_overlap X Y hX hY hinc
  have hVn : V.Nonempty := by by_contra! h; simp [h] at hmass; linarith
  have hVs := card_half_mass X hX A V hs hV hmass hlow
  have hdif : V-V ⊆ Q := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    exact (hQ _).mpr (overlap_near Y hY hε _ (hpair a ha b hb))
  have hVQ : V.card ≤ Q.card := by
    obtain ⟨b,hb⟩ := hVn
    exact card_le_card_of_injOn (fun a => a-b) (fun _ ha => hdif (sub_mem_sub ha hb))
      (fun a _ c _ h => by change a-b=c-b at h; omega)
  have hratio : (F.card:ℝ) ≤ Q.card*(16*Real.exp (81*d*Real.log d)) := calc
    _ ≤ 4*A.card*Real.exp τ := hsize
    _ ≤ 4*(4*Real.exp (2*L)*V.card)*Real.exp τ := by gcongr
    _ = V.card*(16*Real.exp (τ+2*L)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr
  obtain ⟨r,C,φ,hr,hmodel⟩ := BohrModel.build (fun ξ : G => rep ξ) Q F hε hQ
    (fun x hx => (hF x).mpr hx) hd hD hg hwidth hratio
  have hK : 0 ≤ K := by
    have h := (Nat.cast_nonneg (A+A).card).trans hdouble
    exact nonneg_of_mul_nonneg_left h (by exact_mod_cast hA.card_pos)
  have hsum : ((A+V).card:ℝ) ≤ (4*K*Real.exp (2*L))*V.card := calc
    _ ≤ ((A+A).card:ℝ) := by exact_mod_cast card_le_card (add_subset_add_left (hV.trans hs))
    _ ≤ K*A.card := hdouble
    _ ≤ K*(4*Real.exp (2*L)*V.card) := by gcongr
    _ = _ := by ring
  obtain ⟨T,hT,hn,hcov⟩ := ruzsa_covering_add hVn hsum
  refine ⟨r,C,φ,T,hr,hT,hn,?_,?_⟩ <;> rw [hmodel]
  · exact (show (Q.card:ℝ) ≤ F.card by exact_mod_cast card_le_card (filter_subset ..)).trans hsize
  · exact hcov.trans (add_subset_add_left hdif)

private lemma small_increment (X : Law) {l : ℕ} (hl : 0 < l)
    (h : entropy (X^(l+1))-entropy X ≤ l/32) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ l ∧ entropy (X*X^k)-entropy (X^k) ≤ 1/32 := by
  by_contra! hn
  let f := fun i : ℕ => entropy (X^(i+1))
  have hlt (i : ℕ) (hi : i ∈ range l) : (1/32:ℝ) < f (i+1)-f i := by
    have hh := hn (i+1) (by omega) (by have := mem_range.mp hi; omega)
    simpa only [f,pow_succ' X (i+1)] using hh
  have ht : (∑ _ ∈ range l, (1/32:ℝ)) < ∑ i ∈ range l, (f (i+1)-f i) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne') hlt
  rw [sum_range_sub] at ht
  simp [f] at ht
  linarith

/-- Only two convolution powers need entropy-growth estimates. Averaging
chooses a usable smoothing scale; entropy monotonicity controls its mixed law. -/
theorem cover_from_growth (A : Finset ℤ) (hA : A.Nonempty) (X : Law)
    (hX : total X=1) (hs : atoms X ⊆ A)
    {ε τ L d K D : ℝ} {l m n : ℕ} (hl : 0 < l)
    (hdouble : ((A+A).card:ℝ) ≤ K*A.card)
    (hlow : Real.log A.card-L ≤ entropy X)
    (hshort : entropy (X^(l+1))-entropy X ≤ l/32)
    (hlong : entropy (X^(l*m)*uniform (-A)) ≤ Real.log A.card+τ)
    (hε : 0 ≤ ε) (hcut : τ+Real.log 2 ≤ 2*m*ε^2)
    (hd : 2 ≤ d) (hD : d ≤ D*Real.log (2*K)) (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8)
    (hbudget : τ+2*L ≤ 81*d*Real.log d) :
    ∃ (r : ℕ) (C : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ) (centers : Finset ℤ),
      (r:ℝ) ≤ (400*D)*Real.log (2*K) ∧ centers ⊆ A ∧
      (centers.card:ℝ) ≤ 4*K*Real.exp (2*L) ∧
      ((ProgressionLine.image C φ).card:ℝ) ≤ 4*A.card*Real.exp τ ∧
      A ⊆ centers + ProgressionLine.image C φ := by
  obtain ⟨k,_,hk,hinc⟩ := small_increment X hl hshort
  have hkm : k*m ≤ l*m := Nat.mul_le_mul_right m hk
  have hmono := entropy_mul_mono (X^(l*m-k*m)) (X^(k*m)*uniform (-A)) (total_pow X hX _)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hkm] at hmono
  exact cover_from_entropy A hA X (X^k) hX (total_pow X hX k) hs hdouble hlow hinc
    (by rw [← pow_mul]; exact hmono.trans hlong) hε hcut hd hD hg hwidth hbudget

lemma entropy_uniform (A : Finset ℤ) (hA : A.Nonempty) : entropy (uniform A) = Real.log A.card := by
  have hh := total_uniform A hA
  rw [entropy]
  have hlog (t) (ht : t ∈ atoms (uniform A)) : Real.log (wt (uniform A) t) = -Real.log A.card := by
    rw [uniform_atoms _ hA] at ht
    rw [uniform_wt A ht,Real.log_inv]
  rw [sum_congr rfl (fun a ha => congrArg (wt (uniform A) a * ·) (hlog a ha)),← sum_mul]
  change -(total (uniform A)*_) = _
  rw [hh]; ring

lemma entropy_cap (X : Law) (hX : total X=1) (A : Finset ℤ) (hs : atoms X ⊆ A) :
    entropy X ≤ Real.log A.card := by
  have hp (t) (ht : t ∈ atoms X) : 0 < wt X t :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht))
  have hn : (atoms X).Nonempty := by by_contra! he; simp [total,he] at hX
  have hh := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun x hx => (hp x hx).le) hX (fun x hx => inv_pos.mpr (hp x hx))
  change (∑ x ∈ atoms X, wt X x * Real.log ((wt X x)⁻¹)) ≤
    Real.log (∑ x ∈ atoms X, wt X x*(wt X x)⁻¹) at hh
  simp only [Real.log_inv,mul_neg,sum_neg_distrib] at hh
  have he : ∑ x ∈ atoms X, wt X x*(wt X x)⁻¹ = (atoms X).card := by
    rw [sum_congr rfl (fun x hx => mul_inv_cancel₀ (hp x hx).ne')]
    simp
  rw [he] at hh
  exact hh.trans (Real.log_le_log (by exact_mod_cast hn.card_pos) (by exact_mod_cast card_le_card hs))

/-- Ruzsa entropy distance to the uniform law on A (for normalized X). -/
def distUniform (X : Law) (A : Finset ℤ) :=
  entropy (X*uniform (-A))-(entropy X+Real.log A.card)/2

/-- The two bounds in Appendix B (79) suffice, evaluated only at the two
powers used in this application. -/
theorem cover_of_79 (A : Finset ℤ) (hA : A.Nonempty) (X : Law) (hX : total X=1)
    (hs : atoms X ⊆ A) {ε d K D : ℝ} {l m n : ℕ} (hl : 0 < l) (hm : 0 < m)
    (hdouble : ((A+A).card:ℝ) ≤ K*A.card)
    (hdist : distUniform X A ≤ 15*d*Real.log d)
    (hshort : entropy (X^(l+1))-entropy X ≤ d*Real.log (l+1))
    (hlong : entropy (X^(l*m))-entropy X ≤ d*Real.log (l*m))
    (havg : d*Real.log (l+1) ≤ l/32) (hscale : Real.log (l*m) ≤ 6*Real.log d)
    (hε : 0 ≤ ε) (hcut : 21*d*Real.log d+Real.log 2 ≤ 2*m*ε^2)
    (hd : 2 ≤ d) (hD : d ≤ D*Real.log (2*K)) (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8) :
    ∃ (r : ℕ) (C : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ) (T : Finset ℤ),
      (r:ℝ) ≤ 400*D*Real.log (2*K) ∧ T ⊆ A ∧ (T.card:ℝ) ≤ 4*K*Real.exp (60*d*Real.log d) ∧
      ((ProgressionLine.image C φ).card:ℝ) ≤ 4*A.card*Real.exp (21*d*Real.log d) ∧
      A ⊆ T + ProgressionLine.image C φ := by
  have hn : (-A).Nonempty := by simpa using hA
  have hu := total_uniform _ hn
  have hcap := entropy_cap X hX A hs
  have hmin := entropy_mul_mono X (uniform (-A)) hX
  rw [entropy_uniform _ hn,card_neg] at hmin
  unfold distUniform at hdist
  have hlow : Real.log A.card-30*d*Real.log d ≤ entropy X := by linarith
  have hmix := mixed_power_growth X (uniform (-A)) hX hu (Nat.mul_pos hl hm)
  have hsm : entropy (X^(l*m)*uniform (-A)) ≤ Real.log A.card+21*d*Real.log d := by
    linarith [mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ d)]
  have hc := cover_from_growth A hA X hX hs hl hdouble hlow (hshort.trans havg) hsm hε hcut
    hd hD hg hwidth (by linarith)
  simpa only [show 2*(30*d*Real.log d)=60*d*Real.log d by ring] using hc

end
end ShortIntervalExceptions.Spectrum
