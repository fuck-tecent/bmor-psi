import Conjectures.LogRank.SzQuarter.Part24

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentCoarse.Trim
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {v : X → V → ℝ} {K σ a : ℝ} {j Q : ℕ}

def Powers (μ : Law X) (K a : ℝ) (Q : ℕ) (v : X → V → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ Q → Scalar μ K a (fun x => power j (v x))

lemma iso_of_spread (u : Signal μ V)
    (hs : Spread μ u.v (2*(Fintype.card V:ℝ)⁻¹)) : u.ensemble.Isotropic 2 := by
  intro F hF
  change μ.E (fun x => quad F (u.v x)) ≤ _
  rw [trace_second,trace_mul_comm]
  refine ((spread_iff.mp hs).pair hF).trans_eq ?_
  rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
  ring

lemma trimmed_spread (h : Spread μ v ((3/2)*(Fintype.card V:ℝ)⁻¹))
    (hν : Shift μ ν (log (21/20))) (hl : ∀ x, 0 < ν x → 9/10 ≤ vnorm (v x)) :
    Spread ν (fun x => direction (v x)) (2*(Fintype.card V:ℝ)⁻¹) := by
  intro y
  calc
    _ ≤ ν.E (fun x => (10/9)^2*(v x ⬝ᵥ y)^2) := by
      apply ν.E_mono
      intro x hx
      change ((vnorm (v x))⁻¹ • v x ⬝ᵥ y)^2 ≤ _
      rw [smul_dotProduct,smul_eq_mul,mul_pow]
      have hb : (vnorm (v x))⁻¹ ≤ 10/9 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [hl x hx] : 0 < vnorm (v x))]
        linarith only [hl x hx]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr (vnorm_nn _)) hb 2) (sq_nonneg _)
    _ ≤ (21/20)*((10/9)^2*μ.E (fun x => (v x ⬝ᵥ y)^2)) := by
      rw [Law.E_mul_left,Law.E,Law.E,mul_left_comm (21/20:ℝ),mul_sum _ _ (21/20:ℝ)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro x _
      have ht := hν x
      rw [exp_log (by norm_num)] at ht
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ ≤ _ := by
      linarith only [h y,mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ)
        (Fintype.card V))) (dot_nn y)]

lemma normalize_power (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    {A : Mat V} (hA : Op A 1) (u : Signal μ V) (hν : Shift μ ν 1)
    (hc : Scalar μ K a (fun x => power j (u.v x)))
    (hN : (j:ℝ)*tiny K σ ≤ 1)
    (hl : ∀ x, 0 < ν x → 1-tiny K σ^2 ≤ vnorm (A *ᵥ u.v x)) :
    Scalar ν K (a-σ) (fun x => power j (direction (A *ᵥ u.v x))) := by
  have hT : Op (tensorMap fun _ : Fin j => A) 1 := by
    simpa using Op.product (U := fun _ : Fin j => V) (V := fun _ : Fin j => V) (fun _ => hA)
  refine normalized_scalar q.two q.pos ha ha' q.log_small hc (signal_bdd (u.copies j)) hν hT ?_ ?_
  · intro x hx
    rw [power_map,power_norm]
    refine q.denominator.trans ?_
    have ht := one_add_mul_le_pow (show -2 ≤ -(tiny K σ)^2 by
      linarith only [q.lpow_one 2]) j
    have hb : (j:ℝ)*tiny K σ^2 ≤ tiny K σ := by
      rw [sq,← mul_assoc]
      exact mul_le_of_le_one_left q.lpos.le hN
    refine le_trans ?_ (pow_le_pow_left₀ (sub_nonneg.mpr (q.lpow_one 2)) (hl x hx) j)
    rw [sub_eq_add_neg]
    linarith only [ht,hb,q.lle]
  intro x _
  rw [power_map,power_norm,TangentCoarse.direction,power_smul,inv_pow]

lemma norm_trimmed {A : Mat V} (hA : Op A 1) {u : V → ℝ} (hu : vnorm u = 1)
    {w : ℝ} (h : vnorm (u - A *ᵥ u)^2 ≤ w^4) :
    1-w^2 ≤ vnorm (A *ᵥ u) ∧ vnorm (A *ᵥ u) ≤ 1 ∧ vnorm (A *ᵥ u - u) ≤ w^2 := by
  have hr : vnorm (u - A *ᵥ u) ≤ w^2 :=
    le_of_sq_le_sq (h.trans_eq (by ring)) (sq_nonneg _)
  have hv := vnorm_add (A *ᵥ u) (u - A *ᵥ u)
  rw [add_sub_cancel,hu] at hv
  refine ⟨by linarith,(vnorm_small hA.small _).trans hu.le,?_⟩
  rw [← neg_sub,vnorm_neg]
  exact hr

lemma direction_trimmed {v u : V → ℝ} {w : ℝ} (hw : w^2 < 1)
    (h : 1-w^2 ≤ vnorm v ∧ vnorm v ≤ 1 ∧ vnorm (v-u) ≤ w^2) :
    vnorm (direction v - u) ≤ 2*w^2 := by
  have hd := direction_dist (lt_of_lt_of_le (sub_pos.mpr hw) h.1) zero_lt_one
  rw [inv_one,one_smul,div_one,abs_of_nonneg (sub_nonneg.mpr h.2.1)] at hd
  have hu := vnorm_add (direction v - v) (v - u)
  rw [sub_add_sub_cancel] at hu
  linarith only [hd,h.1,h.2.2,hu]

theorem trim_powers (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    (u : Signal μ V) (hc : Scalar μ K a u.v) (hP : Powers μ K a Q u.v)
    (hF : Flat μ u.v (tiny K σ^10)) (hq : (Q:ℝ)*tiny K σ ≤ 1) :
    ∃ (ν : Law X) (v : Signal ν V), Shift μ ν 1 ∧
      Scalar ν K (a-σ) v.v ∧ Powers ν K (a-σ) Q v.v ∧ v.ensemble.Isotropic 2 ∧
      Flat ν v.v (tiny K σ) ∧ Bdd ν (v.v - u.v) (2*tiny K σ^2) := by
  obtain ⟨A,hA,hE,hM⟩ := hF.trim
  have h₀ := q.lpos
  have hl : tiny K σ ^ 2 ≤ 1/10 := by
    linarith only [q.lpow (by decide : 1 ≤ 2),q.lle]
  obtain ⟨ν,hν,hr⟩ := small_event (by positivity : 0 < tiny K σ ^ 4)
    (fun x => sq_nonneg (vnorm (u.v x - A *ᵥ u.v x))) (hM.trans (by
      linarith only [q.absorb (by norm_num : (300:ℝ) ≤ 10^6) (by decide : 4 < 10)]))
  have hs := hν.mono event_cost
  have hg (x) (hx : 0 < ν x) :=
    norm_trimmed hA (signal_norm u (hν.support hx)) (hr x hx)
  have hg' (x) (hx : 0 < ν x) : 9/10 ≤ vnorm (A *ᵥ u.v x) :=
    le_trans (by linarith only [hl]) (hg x hx).1
  let v : Signal ν V := ⟨fun x => direction (A *ᵥ u.v x), fun x hx =>
    direction_unit (lt_of_lt_of_le (by norm_num) (hg' x hx))⟩
  have he : Bdd ν (v.v - u.v) (2*tiny K σ^2) := fun x hx =>
    direction_trimmed (by linarith only [hl]) (hg x hx)
  refine ⟨ν,v,hs,?_,?_,iso_of_spread _ (trimmed_spread hE hν hg'),?_,he⟩
  · exact normalized_scalar q.two q.pos ha ha' q.log_small hc (signal_bdd u)
      hs hA (fun x hx => q.denominator.trans
        ((q.lle.trans (by norm_num)).trans (hg' x hx))) (fun x _ => rfl)
  · intro j hj hj'
    exact normalize_power q ha ha' hA u hs (hP j hj hj')
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') h₀.le).trans hq)
      (fun x hx => (hg x hx).1)
  have hνF := hF.transfer (q.stable ha ha' (signal_bdd u) hc (q.shift_one ha hs))
  refine (hνF.transfer (cov_dist (signal_bdd v) ((signal_bdd u).shift hs) he)).mono ?_
  linarith only [q.lpow (by decide : 2 ≤ 10),q.lpow (by decide : 2 ≤ 50),
    q.absorb (by norm_num : (6:ℝ) ≤ 10^6) (by decide : 1 < 2)]

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Regular
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V P : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P]
    {μ ν : Law X} {K D σ a b : ℝ} {Q L j m : ℕ}

def regSize (D Q σ : ℝ) : ℝ :=
  2 + log (2+(Q+2)) + log (2*((Q+1)*D)) + 1/σ

def restrictSignal (u : Signal μ V) (hν : ν.AC μ) : Signal ν V :=
  ⟨u.v,fun x hx => u.unit _ (hν x hx)⟩

lemma power_dim (hk : 2 ≤ K) (hd : 0 ≤ D) (hV : (Fintype.card V:ℝ) ≤ K^D)
    (hj : j ≤ Q) :
    (Fintype.card (Fin j → V):ℝ) ≤ K^(((Q:ℝ)+1)*D) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hV j).trans ?_
  rw [← rpow_mul_natCast (by linarith : 0 ≤ K),mul_comm]
  exact rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)) hd)

lemma reg_one (h : Regularization L) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1) (hσ : b-a = σ)
    (hr : (2 + log 3 + log (2*D) + 1/σ)^L ≤ log K)
    (hV : (Fintype.card V:ℝ) ≤ K^D) {v : X → V → ℝ} (hv : Bdd μ v 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a v := by
  obtain ⟨ν,hν,hc,_,_⟩ := h (V := fun _ : Unit => V) hk hd ha hb hb'
    (by simpa [hσ,show (2:ℝ)+1 = 3 by norm_num] using hr) (fun _ => hV) μ (fun _ => v) (fun _ => hv.mono (by norm_num))
  exact ⟨ν,hν,hc ()⟩

lemma reg_powers (h : Regularization L) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1) (hσ : b-a = σ)
    (hr : regSize D Q σ ^ L ≤ log K)
    (hV : (Fintype.card V:ℝ) ≤ K^D) (v : Signal μ V) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a v.v ∧ Powers ν K a Q v.v := by
  let J := Option (Fin (Q+1))
  let R : J → Type := Option.rec (motive := fun _ => Type) V (fun i => Fin i.val → V)
  let ι : ∀ j, Fintype (R j) := Option.rec (motive := fun j => Fintype (R j))
    (inferInstanceAs (Fintype V)) (fun i => inferInstanceAs (Fintype (Fin i.val → V)))
  let f : ∀ j, @Signal X _ μ (R j) (ι j) :=
    @Option.rec _ (fun j => @Signal X _ μ (R j) (ι j)) v (fun i => v.copies i.val)
  have hd' : 1 ≤ ((Q:ℝ)+1)*D := one_le_mul_of_one_le_of_one_le (by simp) hd
  have hR : ∀ j, (@Fintype.card (R j) (ι j):ℝ) ≤ K^(((Q:ℝ)+1)*D) := by
    rintro (_|i)
    · exact hV.trans (rpow_le_rpow_of_exponent_le (by linarith)
        (le_mul_of_one_le_left (by linarith) (by simp)))
    exact power_dim hk (by linarith) hV (Nat.le_of_lt_succ i.isLt)
  have hr' : (2 + log (2+(Fintype.card J:ℝ)) + log (2*(((Q:ℝ)+1)*D)) + 1/(b-a))^L ≤
      log K := by
    simpa only [J,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      show (Q:ℝ)+1+1 = Q+2 by ring,hσ,regSize] using hr
  obtain ⟨ν,hν,hc,_,_⟩ := @h X J _ _ R ι K _ a b hk hd' ha hb hb' hr' hR μ
    (fun j => @Signal.v X _ μ (R j) (ι j) (f j)) (by
      rintro (_|i)
      · exact (signal_bdd v).mono (by norm_num)
      exact (signal_bdd (v.copies i.val)).mono (by norm_num))
  exact ⟨ν,hν,hc none,fun j _ hj => hc (some ⟨j,Nat.lt_succ_of_le hj⟩)⟩

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Input
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {y : X → V → ℝ} {K D δ σ a : ℝ}

def lowerScale (K D δ : ℝ) := δ/(1000*(D+1)*(1+log K))

structure Target (μ : Law X) (y : X → V → ℝ) (K D δ a : ℝ) : Prop where
  dim : (Fintype.card V:ℝ) ≤ K^D
  bounded : Bdd μ y 1
  scalar : Scalar μ K a y
  linear : Mixed μ K a y (fun _ (_ : Unit) => 1)
  variance : (δ/10)^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)

structure Input (u : Signal μ U) (K D σ a : ℝ) : Prop where
  lower : K^(0.01:ℝ) ≤ (Fintype.card U:ℝ)
  dim : (Fintype.card U:ℝ) ≤ K^D
  scalar : Scalar μ K (a-σ) u.v
  flat : Flat μ u.v (tiny K σ ^ 16)

lemma lowerScale_pos (hk : 2 ≤ K) (hd : 2 ≤ D) (he : 0 < δ) :
    0 < lowerScale K D δ := by
  have hl := log_nonneg (by linarith : 1 ≤ K)
  unfold lowerScale
  positivity

lemma log_size (hk : 2 ≤ K) (hd : 2 ≤ D)
    (hv : (Fintype.card V:ℝ) ≤ K^D) :
    log ((Fintype.card V:ℝ)+1) ≤ (D+1)*(1+log K) := by
  have hl := log_nonneg (by linarith : 1 ≤ K)
  have hk' : 0 < K := by linarith
  have ht : 1 ≤ K^D := one_le_rpow (by linarith) (by linarith)
  calc
    _ ≤ log (2*K^D) := log_le_log (by positivity) (by linarith)
    _ ≤ _ := by
      rw [log_mul (by norm_num) (by positivity),log_rpow hk']
      linarith only [hl,hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma input_room (q : Slack K σ) (hd : 2 ≤ D) (he : 0 < δ)
    (ha : 0.09 ≤ a) (hs : tiny K σ ≤ lowerScale K D δ ^ 2)
    (hv : (Fintype.card V:ℝ) ≤ K^D) :
    4*K^(-a/3)*K^(0.02:ℝ) + 2*lowerScale K D δ ^ 2*log ((Fintype.card V:ℝ)+1) <
      (δ/10)^2 := by
  let c := (D+1)*(1+log K)
  let w := lowerScale K D δ
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (by linarith)
    (le_add_of_nonneg_right (log_nonneg q.k1))
  have hw : w * c * 1000 = δ := by
    rw [show w = δ/(1000*c) by unfold w c lowerScale; ring]
    field_simp
  have hu : K^(-a/3)*K^(0.02:ℝ) ≤ w^2 := by
    rw [← rpow_add q.k0]
    exact (q.cover (by linarith only [ha,q.le])).trans
      ((pow_le_of_le_one q.lpos.le q.lone (by decide : 100 ≠ 0)).trans hs)
  have hl := log_size q.two hd hv
  change log ((Fintype.card V:ℝ)+1) ≤ c at hl
  have hw' : 0 < w := lowerScale_pos q.two hd he
  calc
    _ ≤ 4*w^2 + 2*w^2*c := by rw [mul_assoc]; gcongr
    _ ≤ 6*w^2*c^2 := by
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg w),
        mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide : 2 ≠ 0)) (sq_nonneg w)]
    _ < _ := by
      rw [← hw]
      linarith only [mul_pos (sq_pos_of_pos hw') (sq_pos_of_pos (zero_lt_one.trans_le hc))]

theorem Target.flatten (h : Target μ y K D δ a)
    (q : Slack K σ) (hd : 2 ≤ D) (he : 0 < δ)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hs : tiny K σ ≤ lowerScale K D δ ^ 2) :
    ∃ (ν : Law X) (U : Type) (_ : Fintype U) (u : Signal ν U)
        (A : Matrix U V ℝ) (w : ℝ),
      Shift μ ν 1 ∧ Input u K D σ a ∧ Fintype.card U ≤ Fintype.card V ∧
      Op A 1 ∧ lowerScale K D δ ≤ w ∧ w ≤ 1 ∧
      Bdd ν (fun x => u.v x - w⁻¹ • (A *ᵥ y x)) (tiny K σ ^ 18) := by
  have hk := q.k0
  have haσ : σ ≤ a := by linarith only [q.le,ha]
  have hv := linear_variance q.two (by linarith only [ha] : 0 < a)
    (q.log_linear haσ) h.bounded h.linear
  have ht := q.lpos.trans_le hs
  obtain ⟨U,hU,b,A,hb,hA,hE,hb',hb'',hl,hd'⟩ := input_flatten
    (by positivity : 0 < K^(0.02:ℝ)) (by positivity) ht h.bounded hv
    ((input_room q hd he ha hs h.dim).trans_le h.variance)
  let w := √((Fintype.card U:ℝ)*b)
  have hb₀ := ht.trans hb'
  have hw : w^2 = (Fintype.card U:ℝ)*b := sq_sqrt hb₀.le
  have hp : 0 < w := sqrt_pos_of_pos hb₀
  have hs' : tiny K σ ≤ w^2 := hw.symm ▸ (hs.trans hb'.le)
  have hy : Bdd μ (fun x => A *ᵥ y x) 1 := fun x hx =>
    (vnorm_small hA.small _).trans (h.bounded x hx)
  obtain ⟨ν,u,hν,hc,hf,hu⟩ := normalize_flat q haσ (by linarith) (hA.scalar h.scalar)
    hy hE hw hp hs'
  have hlow : K^(0.01:ℝ) ≤ (Fintype.card U:ℝ) := by
    refine le_trans ?_ hl
    have hr := (q.cover (by linarith only [q.le] : (-0.01:ℝ) ≤ -σ/1000)).trans
      ((pow_le_of_le_one q.lpos.le q.lone (by decide : 100 ≠ 0)).trans hs)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (rpow_nonneg hk.le _))
    rw [← rpow_add hk]
    norm_num
  refine ⟨ν,U,hU,u,A,w,hν,⟨hlow,(Nat.cast_le.mpr hd').trans h.dim,hc,hf⟩,
    hd',hA,le_of_sq_le_sq (hb'.le.trans_eq hw.symm) hp.le,?_,hu⟩
  exact le_of_sq_le_sq (by rw [hw,one_pow]; exact hb'') zero_le_one

lemma Input.future {u : Signal μ U} (h : Input u K D σ a) (q : Slack K σ)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hν : Shift μ ν (K^(a-2*σ))) :
    Flat ν u.v (tiny K σ ^ 12) := by
  rw [show a-2*σ = a-σ-σ by ring] at hν
  refine (h.flat.transfer (q.stable (by linarith only [ha,q.le]) (by linarith only [ha',q.pos])
    (signal_bdd u) h.scalar hν)).mono ?_
  linarith only [q.lpow (by decide : 16 ≤ 50),
    q.absorb (by norm_num : (2:ℝ) ≤ 10^6) (by decide : 12 < 16)]

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Mark
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν ρ : Law X} {u : Signal μ U} {v : Signal ν V}
    {r : X → U → ℝ} {K D σ a : ℝ} {Q L : ℕ}

structure Ready (v : Signal ν V) (K D σ a : ℝ) (Q : ℕ) : Prop where
  lower : K^rate ≤ (Fintype.card V:ℝ)
  dim : (Fintype.card V:ℝ) ≤ K^D
  scalar : Scalar ν K (a-8*σ) v.v
  powers : Powers ν K (a-8*σ) Q v.v
  iso : v.ensemble.Isotropic 2
  flat : Flat ν v.v (tiny K σ)

lemma mark_weight (hd : 0 < (Fintype.card U:ℝ))
    (he : (3/4:ℝ)*Fintype.card U ≤ (Fintype.card V:ℝ)) (hf : Fintype.card V ≤ Fintype.card U) :
    3/8 ≤ (Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)) ∧
    (Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)) ≤ 1 := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),div_le_one (by positivity)]
  constructor <;> linarith only [he,hd,Nat.cast_le (α := ℝ) |>.mpr hf]

lemma Input.mark_dim (h : Input u K D σ a) (q : Slack K σ)
    (he : (3/4:ℝ)*Fintype.card U ≤ (Fintype.card V:ℝ)) :
    K^rate ≤ (Fintype.card V:ℝ) := by
  have hk := rpow_nonneg q.k0.le rate
  have hh : 2*K^rate ≤ K^(0.01:ℝ) :=
    q.pay (by linarith only [q.lle]) (by unfold rate; linarith only [q.le])
  linarith only [hk,hh,h.lower,he]

lemma Input.nearby (h : Input u K D σ a) (q : Slack K σ)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hρ : Shift μ ρ (K^(a-2*σ)/2))
    (hr : Bdd ρ r 1) (hs : Bdd ρ (r-u.v) (1/100)) (hν : Shift ρ ν (K^(a-3*σ))) :
    Flat ν r (1/16) := by
  have hμ : Shift μ ν (K^(a-2*σ)) :=
    hρ.step hν (by
      have hw := q.pay (a := a-3*σ) (c := a-2*σ)
        (by linarith only [q.lle] : 2*tiny K σ ≤ 1) (by linarith)
      linarith only [hw])
  have hf := h.future q ha ha' hμ
  refine (hf.transfer (cov_dist (hr.shift hν) ((signal_bdd u).shift hμ) (hs.shift hν))).mono ?_
  linarith only [q.lle,q.lpow (by decide : 1 ≤ 12)]

private lemma combine_errors {f g h : X → V → ℝ} {b c : ℝ}
    (h₁ : Bdd μ (f-g) b) (h₂ : Bdd μ (g-h) c) :
    Bdd μ (f-h) (b+c) := by
  simpa only [sub_add_sub_cancel] using h₁.add h₂

theorem Input.mark (h : Input u K D σ a) (q : Slack K σ)
    (hg : Regularization L) (hd : 2 ≤ D) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hl : (2+log 3+log (2*D)+1/σ)^L ≤ log K)
    (hp : regSize D Q σ ^ L ≤ log K) (hQ : (Q:ℝ)*tiny K σ ≤ 1)
    (hρ : Shift μ ρ (K^(a-2*σ)/2)) (hr : Bdd ρ r 1) (hs : Bdd ρ (r-u.v) (1/100)) :
    ∃ (ν : Law X) (V : Type) (_ : Fintype V) (v : Signal ν V) (A : Matrix V U ℝ) (w : ℝ),
      Shift ρ ν (4*K^(a-3*σ)) ∧ Ready v K D σ a Q ∧ Fintype.card V ≤ Fintype.card U ∧
      Op A 1 ∧ 1/2 ≤ w ∧ w ≤ 1 ∧
      Bdd ν (v.v - fun x => w⁻¹ • (A *ᵥ r x)) (tiny K σ) := by
  have hσ := q.pos
  have hσ' := q.le
  have hu : 0 < (Fintype.card U:ℝ) := (rpow_pos_of_pos q.k0 _).trans_le h.lower
  obtain ⟨ν₁,h₁,hc⟩ := reg_one hg q.two (by linarith : 1 ≤ D)
    (by linarith : 0 < a-4*σ) (by linarith : a-4*σ < a-3*σ)
    (by linarith) (by ring) hl h.dim hr
  obtain ⟨V,hV,A,hA,hE,hsize,hsize'⟩ := (h.nearby q ha ha' hρ hr hs h₁).residual hu
  obtain ⟨hw₁,hw₂⟩ := mark_weight hu hsize hsize'
  let w := √((Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)))
  have hw : w^2 = (Fintype.card V:ℝ)*(1/(2*Fintype.card U:ℝ)) := sq_sqrt (by positivity)
  have hw' : 1/2 ≤ w := le_of_sq_le_sq (by rw [hw]; linarith) (sqrt_nonneg _)
  have hb : Bdd ν₁ (fun x => A *ᵥ r x) 1 := fun x hx =>
    (vnorm_small hA.small _).trans (hr x (h₁.support hx))
  obtain ⟨ν₂,v₀,h₂,hc₂,hf₂,he₂⟩ := normalize_flat q (by linarith) (by linarith)
    (hA.scalar hc) hb hE hw (by linarith) (by rw [hw]; linarith only [q.lle,hw₁])
  have hdim := (Nat.cast_le.mpr hsize').trans h.dim
  obtain ⟨ν₃,h₃,hc₃,hp₃⟩ := reg_powers hg q.two (by linarith : 1 ≤ D)
    (by linarith : 0 < a-7*σ) (by linarith : a-7*σ < a-6*σ)
    (by linarith) (by ring) hp hdim v₀
  have hf₃ : Flat ν₃ v₀.v (tiny K σ ^ 10) := by
    have hg := q.stable (by linarith) (by linarith) (signal_bdd v₀) hc₂
      (h₃.mono (rpow_le_rpow_of_exponent_le q.k1 (by linarith only [hσ])))
    refine (hf₂.transfer hg).mono ?_
    linarith only [q.lpow (by decide : 16 ≤ 50),
      q.absorb (by norm_num : (2:ℝ) ≤ 10^6) (by decide : 10 < 16)]
  obtain ⟨ν,v,h₄,hc₄,hp₄,hi,hf,he⟩ := trim_powers q (by linarith) (by linarith)
    (restrictSignal v₀ h₃.change.ac) hc₃ hp₃ hf₃ hQ
  rw [show a-7*σ-σ = a-8*σ by ring] at hc₄ hp₄
  refine ⟨ν,V,hV,v,A,w,?_,⟨h.mark_dim q hsize,hdim,hc₄,hp₄,hi,hf⟩,hsize',hA,hw',?_,?_⟩
  · refine (((h₁.trans h₂).trans h₃).trans h₄).mono ?_
    linarith only [one_le_rpow q.k1 (by linarith : 0 ≤ a-3*σ),
      rpow_le_rpow_of_exponent_le q.k1 (by linarith : a-6*σ ≤ a-3*σ)]
  · exact le_of_sq_le_sq (by rw [hw,one_pow]; exact hw₂) zero_le_one
  · have he' : Bdd ν (v.v - v₀.v) (2*tiny K σ^2) := he
    have hh : Bdd ν (v₀.v - fun x => w⁻¹ • (A *ᵥ r x)) (tiny K σ^18) :=
      he₂.shift (h₃.trans h₄)
    refine (combine_errors he' hh).mono ?_
    linarith only [q.lpow (by decide : 2 ≤ 18),
      q.absorb (by norm_num : (3:ℝ) ≤ 10^6) (by decide : 1 < 2)]

end LogRank.TangentCoarse
end

-- LogRank.TangentOptimize.Spec
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

abbrev Index (J : ℕ) := {j : Fin (J+1) // 2 ≤ j.val}

def penalty (J : ℕ) (L s : ℝ) :=
  10^6 * (J+1:ℝ) * log (10^6*(J+1:ℝ)*L/s) / s

def rangeCost (J : ℕ) (L s : ℝ) :=
  10^6*(J+1:ℝ)*L*penalty J L s/s

def stepCost (D R : ℝ) := (2+D+R)^100

def score (u t : Y → ℝ) := u ⬝ᵥ t - (t ⬝ᵥ t)/2

def fit {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (F : ∀ j, Matrix Y (A j × B j) ℝ)
    (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) :=
  ∑ j, F j *ᵥ prodVec (a j x) (c j x)

def External (μ : Law X) (u : X → Y → ℝ) (F : Matrix Y (P × Z) ℝ) (ε : ℝ) : Prop :=
  ∀ v : P → ℝ, μ.E (fun x => vnorm ((ScaleModel.slice F v)ᵀ *ᵥ u x)^2) ≤ ε * vnorm v^2

def move (A : X → Matrix Y Z ℝ) (z : X → U × Z → ℝ) (x : X) :=
  liftField (A x) z x

def seed (X U : Type) [Fintype U] (_ : X) (i : U × U) : ℝ :=
  if i.1 = i.2 then (√(Fintype.card U : ℝ))⁻¹ else 0

def Certificate (μ : Law X) (z : X → U × Y → ℝ) (K M : ℝ) : Prop :=
  2 ≤ K ∧ 2 ≤ M ∧ Bdd μ z M ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (S : Type) (_ : Fintype S) (s : Signal μ S) (A : Matrix (Y × S) (U × S) ℝ),
        (Fintype.card S : ℝ) ≤ K^(M/δ) ∧ Op A M ∧
        Bdd μ (fun x => z x - rotation A s.v (seed X U) x) δ

def Almost (μ : Law X) (z : X → U × Y → ℝ) (T δ : ℝ) : Prop :=
  ∃ A : Mat (U × Y), Admissible A T ∧ Bdd μ (fun x => z x - A *ᵥ z x) δ

structure Route (X Y Z : Type) where
  I : Type
  [fin : Fintype I]
  variableField : X → I → ℝ
  residual : X → Y → ℝ
  aux : X → Matrix I Z ℝ
  old : X → Matrix Y Z ℝ

instance {X Y Z : Type} (obj : Route X Y Z) : Fintype obj.I := obj.fin

def loss (H R A H' β b m G ε ζ : ℝ) :=
  1000*(H+1)^6*(H'+1)^2*A*G*b^2*m^(-0.225:ℝ) +
    R^10*(H'+1)^2*(1+raw b m)*(β+ε+ζ)

structure Route.Valid (r : Route X Y Z) (μ : Law X) (u : X → Y → ℝ)
    (y : X → Z → ℝ) (K D H R A β : ℝ) : Prop where
  dim : (Fintype.card r.I : ℝ) ≤ K^(4*D)
  var : Bdd μ r.variableField 1
  res : Bdd μ r.residual 1
  auxBound : ∀ x, 0 < μ x → Op (r.aux x) (H^2)
  oldBound : ∀ x, 0 < μ x → Op (r.old x) (H^2)
  certAux : ∀ {U : Type} [Fintype U] {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ},
    ν.AC μ → Certificate ν z K M → Certificate ν (move r.aux z) K (stepCost D R * M)
  certOld : ∀ {U : Type} [Fintype U] {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ},
    ν.AC μ → Certificate ν z K M → Certificate ν (move r.old z) K (stepCost D R * M)
  transport : ∀ {U P : Type} [Fintype U] [Fintype P] {ν : Law X}
      {v : Signal ν U} {p : Signal ν P} {W : Matrix (X × U) X ℝ}
      {e b m T ε C H' ζ : ℝ} {L : ℕ} {z : X → U × Z → ℝ},
    ν.AC μ → (Fintype.card U : ℝ) ≤ K^(5*D) → 1 ≤ b → 0 ≤ ε → 0 ≤ ζ → 1 ≤ H' →
    Estimates v p W K (5*D) e b m T ε C L →
    Named ν p.v r.variableField b → Named ν p.v r.residual b →
    Bdd ν z H' → Almost ν (move r.aux z) T ζ →
    |ν.E (fun x => z x ⬝ᵥ action W y x) -
       ν.E (fun x => move r.old z x ⬝ᵥ action W u x)| ≤
      loss H R A H' β b m (growth C (5*D) e) ε ζ

def optSize (K D J L s β σ : ℝ) :=
  2 + D + J + log (2+log K) + log L + log (1/s) + log (1/β) + 1/σ

def Optimize (n : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X}
    {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (u : X → Y → ℝ) (F : ∀ j, Matrix Y (A j × B j) ℝ)
    (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ)
    (L : Index J → ℝ) {K D Lstar s β α σ : ℝ},
    2 ≤ K → 1 ≤ D → 2 ≤ J → 1 ≤ Lstar → 0 < s → s ≤ 1/4 → 0 < β → β ≤ 1/100 →
    0.05 ≤ α → α ≤ 0.2 → 0 < σ → σ ≤ 1/100 →
    optSize K D J Lstar s β σ ^ n ≤ log K →
    (Fintype.card Y : ℝ) ≤ K^(3*D) → Bdd μ u 1 →
    (∀ j, (Fintype.card (A j) : ℝ) ≤ K^(3*D)) →
    (∀ j, (Fintype.card (B j) : ℝ) ≤ K^(3*D)) →
    Monotone L → (∀ j, 1 ≤ L j) → (∀ j, L j ≤ Lstar) → (∀ j, Op (F j) (L j)) →
    (∀ j, Bdd μ (a j) 1) → (∀ j, Bdd μ (c j) 1) →
    (∀ x, 0 < μ x → s ≤ score (u x) (fit F a c x)) →
    (∀ ν : Law X, Change μ ν (K^(α+2*σ)) → ∀ j,
      External ν u (F j) (s^2/(100*(J:ℝ)^2*(penalty J Lstar s)^4))) →
    ∃ (ν : Law X) (q : Index J) (y : X → A q → ℝ) (r : Route X Y (A q)),
      Change μ ν (K^(α+2*σ)) ∧ Bdd ν y 1 ∧ Scalar ν K α y ∧
      Mixed ν K α y (fun _ (_ : Unit) => 1) ∧
      1/400 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) ∧
      r.Valid ν u y K D (penalty J Lstar s) (rangeCost J Lstar s) ((J:ℝ)*L q) β

def prepSize (K D M δ : ℝ) :=
  2 + D + log (2+log K) + log (2*M/δ)

def testBound (K D M δ : ℝ) (n : ℕ) :=
  exp (prepSize K D M δ ^ n)

def Prepare (n : ℕ) : Prop :=
  ∀ {X U I : Type} [Fintype X] [Fintype U] [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
    {μ : Law X} (z : ∀ i, X → U × Y i → ℝ) {K D M δ α σ : ℝ},
    2 ≤ K → 1 ≤ D → 2 ≤ M → 0 < δ → δ ≤ 1 →
    0.05 ≤ α → α ≤ 0.2 → 0 < σ → σ ≤ 1/100 →
    (prepSize K D M δ + 1/σ)^n ≤ log K →
    0 < Fintype.card U → (Fintype.card U : ℝ) ≤ K^(5*D) →
    (Fintype.card I : ℝ) ≤ M →
    (∀ i, (Fintype.card (Y i) : ℝ) ≤ K^(5*D)) →
    (∀ i, Certificate μ (z i) K M) →
    ∃ ν : Law X, Change μ ν (K^(α+σ)) ∧
      ∀ i, Almost ν (z i) (testBound K D M δ n) δ

end LogRank.TangentOptimize
end

-- LogRank.TangentArity.Spec
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {μ : Law X}

def contract {J : Type} [DecidableEq J] {W : J → Type} [∀ i, Fintype (W i)]
    (i : J) (u : W i → ℝ) (z : (∀ i, W i) → ℝ) (a : ∀ j : {j // j ≠ i}, W j.val) :=
  ∑ w, u w * z ((Equiv.piSplitAt i W).symm (w,a))

def ProductWitness (a : Signal μ U) (K D e : ℝ) (m B A : ℕ) : Prop :=
  ∃ (q : ℕ) (W : Fin q → Type) (_ : ∀ i, Fintype (W i))
      (F : Matrix (∀ i, W i) U ℝ),
    2 ≤ q ∧ (q:ℝ) ≤ (2+D/e)^B ∧
    (∀ i, Fintype.card (W i) ≤ Fintype.card U ^ ⌈(m:ℝ)^((2+D/e)^B)⌉₊) ∧
    Small F ∧
    (∀ i (z : W i → ℝ), μ.E (fun x => vnorm (contract i z (F *ᵥ a.v x))^2) ≤
      K^(-e/10^5) * vnorm z^2) ∧
    exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
      (∀ i, vnorm (b i) ≤ 1) ∧ 1/(m:ℝ)^(q^A) ≤ |(F *ᵥ a.v x) ⬝ᵥ product b|)

def Inverse (B H A : ℕ) : Prop :=
  ∀ {X U : Type} [Fintype X] [Fintype U] [DecidableEq U] {μ : Law X}
    (a : Signal μ U) {K D e : ℝ} {m : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1/10 →
    (2+D/e+log (2+log K))^H ≤ log (m:ℝ) → (2+D/e+log (m:ℝ))^H ≤ log K →
    K^(e/2000) ≤ (Fintype.card U:ℝ) → (Fintype.card U:ℝ) ≤ K^D →
    a.ensemble.Isotropic 2 →
    (∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(m:ℝ)^((2+D/e)^B)⌉₊ → Scalar μ K e (a.copies j).v) →
    1.30*log (m:ℝ) < a.H - (a.copies m).H/m →
    ProductWitness a K D e m B A

def SmallInverse (B H A : ℕ) : Prop :=
  ∀ {X U : Type} [Fintype X] [Fintype U] [DecidableEq U] {μ : Law X}
    (a : Signal μ U) {K D e : ℝ} {m : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1/10 →
    (2+D/e+log (2+log K))^H ≤ log (m:ℝ) → (2+D/e+log (m:ℝ))^H ≤ log K →
    K^(e/2000) ≤ (Fintype.card U:ℝ) → (Fintype.card U:ℝ) ≤ K^D →
    a.ensemble.Isotropic 2 →
    (∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(m:ℝ)^((2+D/e)^B)⌉₊ → Scalar μ K e (a.copies j).v) →
    1.30*log (m:ℝ) < a.H - (a.copies m).H/m →
    ∃ ρ : Law X, Change μ ρ (K^(3*e)) ∧
      ∃ j : ℕ, 2 ≤ j ∧ (j:ℝ) ≤ (2+D/e)^B ∧
      ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (M : Matrix U (V × W) ℝ),
        Small M ∧
        (Fintype.card V:ℝ) ≤ (Fintype.card U:ℝ)^(1/(j:ℝ))*(m:ℝ)^(j^A) ∧
        (Fintype.card W:ℝ) ≤ (Fintype.card U:ℝ) *
          ((Fintype.card U:ℝ)^(1/(j:ℝ))*(m:ℝ)^(j^A)) ∧
        (∀ z : V → ℝ, μ.E (fun x =>
          vnorm (fun w => ∑ v, z v * (Mᵀ *ᵥ a.v x) (v,w))^2) ≤
          K^(-e/10^5) * vnorm z^2) ∧
        ∃ (f : X → V → ℝ) (g : X → W → ℝ), Bdd ρ f 1 ∧ Bdd ρ g 1 ∧
          ∀ x, 0 < ρ x → 1/(m:ℝ)^(j^A) ≤ a.v x ⬝ᵥ (M *ᵥ prodVec (f x) (g x))

end LogRank.TangentArity
end

-- LogRank.TangentCoarse.External
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {X U V A B : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ}
    {D : Matrix V U ℝ} {F : Matrix V (A × B) ℝ} {K σ e : ℝ}

lemma outerAux_unit {T : Matrix U (A × B) ℝ}
    (h : ∀ z : A → ℝ, vnorm z ≤ 1 →
      μ.E (fun x => vnorm ((slice T z)ᵀ *ᵥ u x)^2) ≤ e) :
    External μ u T e := by
  intro z
  obtain ⟨w,hw,hz⟩ := unit_direction z
  conv_lhs => rw [hz]
  simp only [slice_smul,transpose_smul,smul_mulVec,vnorm_scale,
    abs_of_nonneg (vnorm_nn _),mul_pow,Law.E_mul_left]
  rw [mul_comm e]
  exact mul_le_mul_of_nonneg_left (h w hw) (sq_nonneg _)

lemma slice_test (F : Matrix V (A × B) ℝ) (z : A → ℝ) (v : V → ℝ) :
    (slice F z)ᵀ *ᵥ v = fun w => ∑ i, z i * (Fᵀ *ᵥ v) (i,w) := by
  funext w
  simp only [mulVec_apply,dotProduct,row,transpose_apply,slice_entry,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma outerAux_map (q : Slack K σ) (hD : Op D 1) (hF : Small F)
    (hd : Fintype.card V ≤ Fintype.card U) (hp : 0 < (Fintype.card V:ℝ))
    (hu : Flat μ u (tiny K σ)) (hv : Flat ν v (tiny K σ))
    (hf : ∀ z : A → ℝ, ν.E (fun x =>
      vnorm (fun w => ∑ i, z i * (Fᵀ *ᵥ v x) (i,w))^2) ≤
        K^(-rate/10^5) * vnorm z^2) :
    External μ u (Dᵀ * F) (3*tiny K σ) := by
  apply outerAux_unit
  intro z hz
  have ht : Op (slice F z) 1 := ((Op.of_small hF).slice z).mono (by rwa [one_mul])
  have hf' : ν.E (fun x => vnorm ((slice F z)ᵀ *ᵥ v x)^2) ≤ tiny K σ := by
    simp only [slice_test]
    have hk := rpow_nonneg q.k0.le (-rate/10^5)
    exact (hf z).trans ((mul_le_of_le_one_right hk (pow_le_one₀ (vnorm_nn _) hz)).trans
      q.outerAux_loss)
  have hE := (abs_le.mp (hv.test ht.transpose)).1
  have he : (slice (Dᵀ * F) z)ᵀ = (slice F z)ᵀ * D := by
    rw [slice,slice,Matrix.mul_assoc,transpose_mul,transpose_transpose]
  rw [he]
  have hI := (abs_le.mp (hu.test (ht.transpose.on_right hD))).2
  have hn : hs2 ((slice F z)ᵀ * D) ≤ hs2 (slice F z)ᵀ := by
    rw [← fnorm_sq,← fnorm_sq]
    exact pow_le_pow_left₀ (fnorm_nn _) (fnorm_small_right hD.small _) _
  have hq := mul_le_mul (one_div_le_one_div_of_le hp (Nat.cast_le.mpr hd)) hn
    (hs2_nn _) (by positivity)
  simp only [one_div] at hq
  linarith only [hf',hE,hI,hq]

lemma witness_pair (hF : Small F)
    {u : U → ℝ} {v : V → ℝ} {x : A → ℝ} {y : B → ℝ} {w η : ℝ}
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) (hw : 1/2 ≤ w) (he : 0 ≤ η)
    (hu : vnorm (v - w⁻¹ • (D *ᵥ u)) ≤ η)
    (hv : 3*η ≤ v ⬝ᵥ (F *ᵥ prodVec x y)) :
    η ≤ u ⬝ᵥ ((Dᵀ * F) *ᵥ prodVec x y) := by
  have ht := dot_bound (v - w⁻¹ • (D *ᵥ u)) (F *ᵥ prodVec x y)
  have hn : vnorm (F *ᵥ prodVec x y) ≤ 1 := (vnorm_small hF (prodVec x y)).trans (by
    rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hy).trans hx)
  have hh := (le_abs_self _).trans
    (ht.trans ((mul_le_of_le_one_right (vnorm_nn _) hn).trans hu))
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  rw [← mulVec_mulVec,mv_dot,transpose_transpose]
  have hp : 0 < w := by linarith
  have h : 2*η ≤ w⁻¹*((D *ᵥ u) ⬝ᵥ (F *ᵥ prodVec x y)) := by linarith only [hv,hh]
  exact le_trans (by nlinarith only [hw,he]) ((le_inv_mul_iff₀ hp).mp h)

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Piece
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize

structure Piece (X U : Type) where
  L : Type
  R : Type
  [left : Fintype L]
  [right : Fintype R]
  F : Matrix U (L × R) ℝ
  f : X → L → ℝ
  g : X → R → ℝ

instance {X U : Type} (obj : Piece X U) : Fintype obj.L := obj.left
instance {X U : Type} (obj : Piece X U) : Fintype obj.R := obj.right

namespace Piece

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V]
    [Fintype W] [Fintype I] [Fintype J] {μ ν : Law X} {u : X → U → ℝ}
    {k l d e z c : ℝ} {p q : Piece X U}

def value (p : Piece X U) (x : X) := p.F *ᵥ prodVec (p.f x) (p.g x)

def response (p : Piece X U) (u : X → U → ℝ) (w : p.L → ℝ) (x : X) :=
  (slice p.F w)ᵀ *ᵥ u x

structure Valid (p : Piece X U) (μ : Law X) (u : X → U → ℝ) (k d e z : ℝ) : Prop where
  nn : 0 ≤ k
  dimL : (Fintype.card p.L:ℝ) ≤ k*d
  dimR : (Fintype.card p.R:ℝ) ≤ k*e
  op : Op p.F k
  fbound : Bdd μ p.f k
  gbound : Bdd μ p.g k
  marginal : ∀ ρ, Flat ρ u z → ∀ w, rms ρ (p.response u w) ≤ k*√(3*z)*vnorm w

lemma Valid.shift (h : p.Valid μ u k d e z) (hν : Shift μ ν c) : p.Valid ν u k d e z :=
  ⟨h.nn,h.dimL,h.dimR,h.op,h.fbound.shift hν,h.gbound.shift hν,h.marginal⟩

abbrev blank (X U : Type) : Piece X U :=
  ⟨Empty,Empty,0,fun _ => 0,fun _ => 0⟩

omit [Fintype X] [Fintype U] in
lemma blank_value (x : X) : (blank X U).value x = 0 := by simp [value,blank]

lemma blank_valid : (blank X U).Valid μ u 0 d e z := by
  refine ⟨le_rfl,by simp [blank],by simp [blank],Op.zero _ _,
    fun x _ => by simp [blank],fun x _ => by simp [blank],?_⟩
  intro ρ _ w
  simp [rms,response,blank,slice]

abbrev block (B : Matrix U (V × W) ℝ) (f : X → V → ℝ) (g : X → W → ℝ) (c : ℝ) : Piece X U :=
  ⟨V,W,c • B,f,g⟩

lemma block_valid {B : Matrix U (V × W) ℝ} {f : X → V → ℝ} {g : X → W → ℝ}
    (hB : Small B) (hf : Bdd μ f 1) (hg : Bdd μ g 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hV : (Fintype.card V:ℝ) ≤ d) (hW : (Fintype.card W:ℝ) ≤ e)
    (he : ∀ ρ, Flat ρ u z → External ρ u B (3*z)) :
    (block B f g c).Valid μ u 1 d e z := by
  refine ⟨zero_le_one,by simpa [block] using hV,by simpa [block] using hW,
    ((Op.of_small hB).scale hc).mono (by rwa [mul_one]),hf,hg,?_⟩
  intro ρ hρ w
  have h := he ρ hρ w
  change rms ρ (fun x => (slice (c • B) w)ᵀ *ᵥ u x) ≤ _
  simp only [slice,Matrix.smul_mul,transpose_smul,smul_mulVec,rms_smul,abs_of_nonneg hc,one_mul]
  refine (mul_le_of_le_one_left (rms_nn _ _) hc').trans ?_
  exact (sqrt_le_sqrt h).trans_eq (by rw [sqrt_mul' _ (sq_nonneg _),sqrt_sq (vnorm_nn _)])

abbrev leftMap (V W : Type) : Matrix V (V ⊕ W) ℝ := (push Sum.inl)ᵀ
abbrev rightMap (V W : Type) : Matrix W (V ⊕ W) ℝ := (push Sum.inr)ᵀ

lemma left_op (V W : Type) [Fintype V] [Fintype W] : Op (leftMap V W) 1 :=
  (Op.push Sum.inl_injective).transpose

lemma right_op (V W : Type) [Fintype V] [Fintype W] : Op (rightMap V W) 1 :=
  (Op.push Sum.inr_injective).transpose

lemma append_norm (f : V → ℝ) (g : W → ℝ) :
    vnorm (Sum.elim f g) ≤ vnorm f + vnorm g := by
  apply le_of_sq_le_sq _ (add_nonneg (vnorm_nn _) (vnorm_nn _))
  rw [add_sq,vnorm_sq,vnorm_sq,vnorm_sq]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  linarith only [mul_nonneg (vnorm_nn f) (vnorm_nn g)]

abbrev merge (p q : Piece X U) : Piece X U :=
  ⟨p.L ⊕ q.L,p.R ⊕ q.R,
    p.F * (leftMap p.L q.L ⊗ₖ leftMap p.R q.R) +
      q.F * (rightMap p.L q.L ⊗ₖ rightMap p.R q.R),
    fun x => Sum.elim (p.f x) (q.f x),fun x => Sum.elim (p.g x) (q.g x)⟩

lemma left_elim (f : V → ℝ) (g : W → ℝ) : leftMap V W *ᵥ Sum.elim f g = f :=
  funext fun i => push_tr_apply _ _ i

lemma right_elim (f : V → ℝ) (g : W → ℝ) : rightMap V W *ᵥ Sum.elim f g = g :=
  funext fun i => push_tr_apply _ _ i

omit [Fintype X] [Fintype U] in
lemma merge_value (p q : Piece X U) (x : X) :
    (merge p q).value x = p.value x + q.value x := by
  change (p.F * (leftMap p.L q.L ⊗ₖ leftMap p.R q.R) +
      q.F * (rightMap p.L q.L ⊗ₖ rightMap p.R q.R)) *ᵥ
        prodVec (Sum.elim (p.f x) (q.f x)) (Sum.elim (p.g x) (q.g x)) = _
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,kron_prodVec,kron_prodVec,
    left_elim,left_elim,right_elim,right_elim]
  rfl

omit [Fintype U] in
lemma slice_pull (F : Matrix U (V × W) ℝ) (A : Matrix V I ℝ) (B : Matrix W J ℝ)
    (w : I → ℝ) : slice (F * (A ⊗ₖ B)) w = slice F (A *ᵥ w) * B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [slice_apply,← mulVec_mulVec,kron_prodVec,← mulVec_mulVec,slice_apply]

omit [Fintype X] in
lemma merge_response (p q : Piece X U) (u : X → U → ℝ)
    (w : p.L ⊕ q.L → ℝ) (x : X) :
    (merge p q).response u w x =
      (leftMap p.R q.R)ᵀ *ᵥ p.response u (leftMap p.L q.L *ᵥ w) x +
      (rightMap p.R q.R)ᵀ *ᵥ q.response u (rightMap p.L q.L *ᵥ w) x := by
  have ha (A B : Matrix U ((p.L ⊕ q.L) × (p.R ⊕ q.R)) ℝ) :
      slice (A+B) w = slice A w + slice B w := Matrix.add_mul _ _ _
  change (slice (p.F * (leftMap p.L q.L ⊗ₖ leftMap p.R q.R) +
      q.F * (rightMap p.L q.L ⊗ₖ rightMap p.R q.R)) w)ᵀ *ᵥ u x = _
  rw [ha,slice_pull,slice_pull,transpose_add,transpose_mul,transpose_mul,add_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec]
  rfl

lemma Valid.extend (h : p.Valid μ u k d e z) {A : Matrix p.L I ℝ} {B : Matrix p.R J ℝ}
    (hA : Op A 1) (hB : Op B 1) (hν : Flat ν u z) (w : I → ℝ) :
    rms ν (fun x => Bᵀ *ᵥ p.response u (A *ᵥ w) x) ≤ k*√(3*z)*vnorm w := by
  refine (rms_map hB.transpose _ _).trans ?_
  rw [one_mul]
  exact (h.marginal _ hν _).trans (mul_le_mul_of_nonneg_left (vnorm_small hA.small _)
    (mul_nonneg h.nn (sqrt_nonneg _)))

lemma Valid.merge (h : p.Valid μ u k d e z) (g : q.Valid μ u l d e z) :
    (p.merge q).Valid μ u (k+l) d e z := by
  refine ⟨add_nonneg h.nn g.nn,?_,?_,?_,?_,?_,?_⟩
  · change (Fintype.card (p.L ⊕ q.L):ℝ) ≤ _
    rw [Fintype.card_sum,Nat.cast_add,add_mul]
    exact add_le_add h.dimL g.dimL
  · change (Fintype.card (p.R ⊕ q.R):ℝ) ≤ _
    rw [Fintype.card_sum,Nat.cast_add,add_mul]
    exact add_le_add h.dimR g.dimR
  · exact (h.op.on_right (by simpa only [mul_one] using (left_op p.L q.L).kron (left_op p.R q.R))).add
      (g.op.on_right (by simpa only [mul_one] using (right_op p.L q.L).kron (right_op p.R q.R)))
  · exact fun x hx => (append_norm _ _).trans (add_le_add (h.fbound x hx) (g.fbound x hx))
  · exact fun x hx => (append_norm _ _).trans (add_le_add (h.gbound x hx) (g.gbound x hx))
  intro ρ hρ w
  have hw : (p.merge q).response u w = fun x =>
      (leftMap p.R q.R)ᵀ *ᵥ p.response u (leftMap p.L q.L *ᵥ w) x +
      (rightMap p.R q.R)ᵀ *ᵥ q.response u (rightMap p.L q.L *ᵥ w) x :=
    funext (merge_response p q u w)
  rw [hw,add_mul,add_mul]
  exact (rms_add _ _ _).trans (add_le_add
    (h.extend (left_op _ _) (left_op _ _) hρ w)
    (g.extend (right_op _ _) (right_op _ _) hρ w))

lemma Valid.outerAux (h : p.Valid μ u k d e z) (hν : Flat ν u z)
    (hz : 0 ≤ z) (hc : 0 ≤ c) {b : ℝ} (hb : c^2*k^2*(3*z) ≤ b) :
    External ν u (c • p.F) b := by
  intro w
  have he := h.marginal ν hν w
  have hs : (fun x => (slice (c • p.F) w)ᵀ *ᵥ u x) = fun x => c • p.response u w x := by
    funext x
    rw [slice,Matrix.smul_mul,transpose_smul,smul_mulVec]
    rfl
  rw [← rms_sq,hs,rms_smul,abs_of_nonneg hc]
  refine (pow_le_pow_left₀ (mul_nonneg hc (rms_nn _ _))
    (mul_le_mul_of_nonneg_left he hc) 2).trans ?_
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ 3*z)]
  exact (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb (sq_nonneg (vnorm w)))

end Piece
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.History
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
  {μ ν : Law X} {J i : ℕ} {u : X → U → ℝ} {M d e : Index J → ℝ} {R z c : ℝ}

structure History (X U : Type) (J : ℕ) where
  p : Index J → Piece X U
  k : Index J → ℝ

namespace History
variable {h : History X U J}

def total (h : History X U J) (x : X) : U → ℝ := ∑ j, (h.p j).value x

structure Valid (h : History X U J) (μ : Law X) (u : X → U → ℝ)
    (M d e : Index J → ℝ) (R z : ℝ) (i : ℕ) : Prop where
  groups : ∀ j, (h.p j).Valid μ u (h.k j) (d j) (e j) z
  energy : ∀ x, 0 < μ x → vnorm (u x - h.total x)^2 + (i:ℝ) * (R⁻¹)^2 ≤ 1
  charges : ∀ x, 0 < μ x → ∀ j, vnorm (u x - h.total x)^2 + h.k j * ((M j)⁻¹)^2 ≤ 1

lemma Valid.shift (a : h.Valid μ u M d e R z i) (b : Shift μ ν c) :
    h.Valid ν u M d e R z i :=
  ⟨fun j => (a.groups j).shift b,fun x hx => a.energy x (b.support hx),
    fun x hx => a.charges x (b.support hx)⟩

lemma Valid.residual (a : h.Valid μ u M d e R z i) : Bdd μ (u-h.total) 1 := by
  intro x hx
  apply le_of_sq_le_sq _ zero_le_one
  rw [Pi.sub_apply,one_pow]
  exact (le_add_of_nonneg_right (by positivity)).trans (a.energy x hx)

private lemma pay {s t w : ℝ} (hs : 0 < s) (h : w^2 + t*(s⁻¹)^2 ≤ 1) :
    t ≤ s^2 := by
  rw [inv_pow,← div_eq_mul_inv] at h
  exact (div_le_one (by positivity)).mp (by linarith only [h,sq_nonneg w])

lemma Valid.count (a : h.Valid μ u M d e R z i) (hR : 0 < R) : (i:ℝ) ≤ R^2 := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  exact pay hR (a.energy x hx)

lemma Valid.charged (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    h.k j ≤ M j^2 := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  exact pay hj (a.charges x hx j)

def initial (X U : Type) (J : ℕ) : History X U J :=
  ⟨fun _ => Piece.blank X U,fun _ => 0⟩

lemma initial_valid (a : Bdd μ u 1) : (initial X U J).Valid μ u M d e R z 0 := by
  have hh (x : X) (hx : 0 < μ x) : vnorm (u x)^2 ≤ 1 :=
    pow_le_one₀ (vnorm_nn _) (a x hx)
  refine ⟨fun _ => Piece.blank_valid,fun x hx => ?_,fun x hx _ => ?_⟩ <;>
    simpa [total,initial,Piece.blank_value] using hh x hx

def extend (h : History X U J) (j : Index J) (p : Piece X U) : History X U J :=
  ⟨fun l => if j = l then (h.p l).merge p else h.p l,
   fun l => if j = l then h.k l + 1 else h.k l⟩

omit [Fintype X] [Fintype U] in
lemma extend_total (h : History X U J) (j : Index J) (p : Piece X U) (x : X) :
    (h.extend j p).total x = h.total x + p.value x := by
  have ht (l : Index J) :
      ((h.extend j p).p l).value x = (h.p l).value x + if j = l then p.value x else 0 := by
    by_cases he : j = l <;> simp [extend,he,Piece.merge_value]
  simp only [total,ht,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

lemma Valid.extend (a : h.Valid μ u M d e R z i) {j : Index J} {p : Piece X U}
    (b : p.Valid μ u 1 (d j) (e j) z) (hj : 0 < M j) (hl : M j ≤ R)
    (he : ∀ x, 0 < μ x →
      vnorm (u x - h.total x - p.value x)^2 + ((M j)⁻¹)^2 ≤ vnorm (u x - h.total x)^2) :
    (h.extend j p).Valid μ u M d e R z (i+1) := by
  refine ⟨?_,?_,?_⟩
  · intro l
    by_cases hl : j = l
    · subst l
      simpa only [History.extend,ite_true] using (a.groups j).merge b
    simpa only [History.extend,ite_eq_right hl] using a.groups l
  · intro x hx
    rw [extend_total,← sub_sub,Nat.cast_add,Nat.cast_one]
    have hw := pow_le_pow_left₀ (inv_nonneg.mpr (hj.le.trans hl))
      (by simpa only [one_div] using one_div_le_one_div_of_le hj hl : R⁻¹ ≤ (M j)⁻¹) 2
    linarith only [a.energy x hx,he x hx,hw]
  · intro x hx l
    rw [extend_total,← sub_sub]
    by_cases hl : j = l
    · subst l
      simp only [History.extend,ite_true]
      linarith only [he x hx,a.charges x hx j]
    simp only [History.extend,ite_eq_right hl]
    linarith only [he x hx,a.charges x hx l,sq_nonneg ((M j)⁻¹)]

omit [Fintype X] in
lemma block_energy {B : Matrix U (V × W) ℝ} {f : X → V → ℝ} {g : X → W → ℝ}
    {r : U → ℝ} {x : X} {t : ℝ} (hB : Small B) (hf : vnorm (f x) ≤ 1)
    (hg : vnorm (g x) ≤ 1) (ht : 0 ≤ t) (hr : t ≤ r ⬝ᵥ (B *ᵥ prodVec (f x) (g x))) :
    vnorm (r - (Piece.block B f g t).value x)^2 + t^2 ≤ vnorm r^2 := by
  have hn : vnorm (B *ᵥ prodVec (f x) (g x)) ≤ 1 := (vnorm_small hB _).trans (by
    rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hg).trans hf)
  change vnorm (r - (t • B) *ᵥ prodVec (f x) (g x))^2 + t^2 ≤ _
  rw [smul_mulVec,vnorm_sq,dot_sub_sq,← vnorm_sq,← vnorm_sq,dotProduct_smul,smul_eq_mul,
    vnorm_scale,abs_of_nonneg ht,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hr ht,
    mul_le_mul_of_nonneg_left (pow_le_one₀ (vnorm_nn _) hn (n := 2)) (sq_nonneg t)]

end History
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Group
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {X U : Type} [Fintype X] [Fintype U] {μ ν : Law X} {J i : ℕ}
  {u : X → U → ℝ} {M d e : Index J → ℝ} {R z c s : ℝ}

namespace History
variable {h : History X U J}

def maps (h : History X U J) (M : Index J → ℝ) (j : Index J) :=
  (M j^4/2) • (h.p j).F

def lefts (h : History X U J) (M : Index J → ℝ) (j : Index J) :=
  (M j^2)⁻¹ • (h.p j).f

def rights (h : History X U J) (M : Index J → ℝ) (j : Index J) :=
  (M j^2)⁻¹ • (h.p j).g

omit [Fintype X] [Fintype U] in
lemma grouped (hM : ∀ j, 0 < M j) (h : History X U J) (x : X) :
    fit (h.maps M) (h.lefts M) (h.rights M) x = (1/2:ℝ) • h.total x := by
  rw [fit,total,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [maps,lefts,rights,Pi.smul_apply,ScaleAlgebra.prodVec_scale,
    smul_mulVec,mulVec_smul,smul_smul,Piece.value]
  have hj := hM j
  rw [show ((M j ^ 2)⁻¹ * (M j ^ 2)⁻¹) * (M j ^ 4 / 2) = 1/2 by field_simp]

omit [Fintype X] in
lemma half_score {x y : U → ℝ} (hx : vnorm x = 1)
    (hr : vnorm (x-y) ≤ 1) (ht : 8*s ≤ vnorm y ^ 2) :
    s ≤ score x ((1/2:ℝ) • y) := by
  have he := pow_le_one₀ (vnorm_nn _) hr (n := 2)
  rw [vnorm_sq,dot_sub_sq,← vnorm_sq,hx] at he
  rw [vnorm_sq] at ht
  simp only [score,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  linarith only [he,ht]

lemma Valid.score (a : h.Valid μ u M d e R z i) (hM : ∀ j, 0 < M j)
    (hu : ∀ x, 0 < μ x → vnorm (u x) = 1) (ht : ∀ x, 0 < μ x → 8*s ≤ vnorm (h.total x)^2) :
    ∀ x, 0 < μ x → s ≤ TangentOptimize.score (u x) (fit (h.maps M) (h.lefts M) (h.rights M) x) := by
  intro x hx
  rw [grouped hM]
  exact half_score (hu x hx) (a.residual x hx) (ht x hx)

lemma Valid.op (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    Op (h.maps M j) (M j^6) := by
  refine ((a.groups j).op.scale (by positivity : 0 ≤ M j^4/2)).mono ?_
  refine (mul_le_mul_of_nonneg_left (a.charged hj) (by positivity)).trans ?_
  rw [show M j^4 / 2 * M j^2 = M j^6/2 by ring]
  exact half_le_self (by positivity)

private lemma scale_unit {V : Type} [Fintype V] {f : X → V → ℝ} {k m : ℝ}
    (hb : Bdd μ f k) (hk : k ≤ m^2) (hm : 0 < m) : Bdd μ ((m^2)⁻¹ • f) 1 := by
  refine ((hb.mono hk).smul (m^2)⁻¹).mono ?_
  rw [abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

lemma Valid.left (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    Bdd μ (h.lefts M j) 1 := scale_unit (a.groups j).fbound (a.charged hj) hj

lemma Valid.right (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    Bdd μ (h.rights M j) 1 := scale_unit (a.groups j).gbound (a.charged hj) hj

lemma Valid.outerAux (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j)
    (hz : 0 ≤ z) (hν : Flat ν u z) (hc : 3*z*M j^12 ≤ c) :
    External ν u (h.maps M j) c := by
  refine (a.groups j).outerAux hν hz (by positivity : 0 ≤ M j^4/2) ?_
  refine le_trans ?_ hc
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (a.groups j).nn (a.charged hj) 2) (sq_nonneg _)) (by positivity)).trans ?_
  rw [show (M j ^ 4 / 2)^2 * (M j^2)^2 * (3*z) = 3*z*M j^12/4 by ring]
  exact div_le_self (by positivity) (by norm_num)

lemma dichotomy (h : History X U J) (μ : Law X) (s : ℝ) :
    ∃ ν, Shift μ ν 1 ∧
      ((∀ x, 0 < ν x → 8*s ≤ vnorm (h.total x)^2) ∨ Bdd ν ((u-h.total)-u) √(8*s)) := by
  let P (x : X) := 8*s ≤ vnorm (h.total x)^2
  have hc : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  by_cases he : 1/2 ≤ μ.prob P
  · obtain ⟨ν,hν,hp⟩ := Shift.on_weight (by norm_num : (0:ℝ)<2) (by rwa [← one_div] : (2:ℝ)⁻¹ ≤ μ.prob P)
    exact ⟨ν,hν.mono hc,Or.inl hp⟩
  have hp : (2:ℝ)⁻¹ ≤ μ.prob (fun x => ¬P x) := by
    rw [Stretched.prob_not]
    linarith
  obtain ⟨ν,hν,hp⟩ := Shift.on_weight (by norm_num : (0:ℝ)<2) hp
  refine ⟨ν,hν.mono hc,Or.inr ?_⟩
  intro x hx
  simp only [Pi.sub_apply,sub_right_comm (u x),sub_self,zero_sub,vnorm_neg]
  exact le_sqrt_of_sq_le (le_of_not_ge (hp x hx))

end History
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Plan
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity

structure Tools where
  B : ℕ
  H : ℕ
  A : ℕ
  N : ℕ
  G : ℕ
  C : ℝ
  L : ℕ
  hB : 1 ≤ B
  hA : 1 ≤ A
  hC : 1 ≤ C
  inverse : SmallInverse B H A
  optimize : Optimize N
  prepare : Prepare N
  reg : Regularization G
  tangent : Tangent C L

structure Plan (_t : Tools) where
  K : ℝ
  D : ℝ
  σ : ℝ
  δ : ℝ
  m₀ : ℕ
  hk : 2 ≤ K
  hd : 2 ≤ D
  hσ : 0 < σ
  hσ' : σ ≤ 1/(10^4*((levels D:ℝ)+1))
  hδ : 0 < δ
  hδ' : δ ≤ 1/4
  hm : 1 ≤ m₀

def copiesAt (m : ℕ) := ⌈(m:ℝ)^(1.02:ℝ)⌉₊

def advance (A m j : ℕ) := m^(j^(A+16))

namespace Plan
variable {t : Tools} (p : Plan t)

def J := ⌈ratio p.D ^ t.B⌉₊
def Q (m : ℕ) := 2*⌈(copiesAt m:ℝ)^(ratio p.D ^ t.B)⌉₊
def price (m : ℕ) (j : Index p.J) := (m:ℝ)^(j.val.val^(t.A+4))
def width (m : ℕ) (d : ℝ) (j : Index p.J) :=
  d^(1/(j.val.val:ℝ))*p.price m j
def companion (m : ℕ) (d : ℝ) (j : Index p.J) := d*p.width m d j
def coeff (m : ℕ) (j : Index p.J) := p.price m j ^ 6
def markDim (m : ℕ) (d : ℝ) (j : Index p.J) := p.price m j ^ 2 * p.width m d j
def capExp (_p : Plan t) := (t.B+4)*(t.A+20)
def cap := (p.m₀:ℝ)^(ratio p.D ^ p.capExp)
def G₀ := growth t.C (5*p.D) rate
def s := ((10^6*p.G₀)^4)⁻¹
def β := (p.cap^100)⁻¹
def penalty₀ := penalty p.J p.cap p.s
def R := rangeCost p.J p.cap p.s
def marg := p.s^2/(100*(p.J:ℝ)^2*p.penalty₀^4)
def rounds := ⌈p.cap^2⌉₊ + 1

lemma k1 : 1 ≤ p.K := by linarith only [p.hk]
lemma k0 : 0 < p.K := zero_lt_one.trans_le p.k1
lemma d1 : 1 ≤ p.D := by linarith only [p.hd]
lemma d0 : 0 < p.D := zero_lt_one.trans_le p.d1
lemma m1 : 1 ≤ (p.m₀:ℝ) := by exact_mod_cast p.hm
lemma ratio_two : 2 ≤ ratio p.D := le_add_of_nonneg_right (div_nonneg p.d0.le
  (by norm_num [rate]))
lemma ratio_one : 1 ≤ ratio p.D := by linarith only [p.ratio_two]
lemma arity : 2 ≤ p.J := by
  have hh : (2:ℝ) ≤ (p.J:ℝ) :=
    p.ratio_two.trans ((le_self_pow₀ p.ratio_one (Nat.ne_of_gt t.hB)).trans (Nat.le_ceil _))
  exact_mod_cast hh

lemma jle {j : ℕ} (hj : (j:ℝ) ≤ (2+p.D/rate)^t.B) : j ≤ p.J :=
  Nat.cast_le (α := ℝ) |>.mp (hj.trans (Nat.le_ceil _))

lemma cap_one : 1 ≤ p.cap := one_le_rpow p.m1 (pow_nonneg (by linarith only [p.ratio_one]) _)
lemma cap_pos : 0 < p.cap := zero_lt_one.trans_le p.cap_one

lemma price_ge {m : ℕ} (hm : 1 ≤ m) (j : Index p.J) : 1 ≤ p.price m j :=
  one_le_pow₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ))

lemma coeff_ge {m : ℕ} (hm : 1 ≤ m) (j : Index p.J) : 1 ≤ p.coeff m j :=
  one_le_pow₀ (p.price_ge hm j)

lemma coeff_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (p.coeff m) := by
  intro j l hj
  have hh : j.val.val ≤ l.val.val := hj
  exact pow_le_pow_left₀ (zero_le_one.trans (p.price_ge hm j))
    (pow_le_pow_right₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ))
      (Nat.pow_le_pow_left hh _)) 6

lemma g_one : 1 ≤ p.G₀ := by
  have hc := t.hC
  have hd := p.d0
  unfold G₀ growth rate
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr (by positivity))

lemma score_pos : 0 < p.s := by
  have hg := zero_lt_one.trans_le p.g_one
  unfold s
  positivity

lemma β_pos : 0 < p.β := by
  have hm := p.cap_pos
  unfold β
  positivity

lemma score_size : p.s ≤ 1/4 := by
  rw [s,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    exact le_trans (by norm_num : (4:ℝ) ≤ 10^6)
      ((le_mul_of_one_le_right (by norm_num) p.g_one).trans
        (le_self_pow₀ (by linarith only [p.g_one]) (by decide))))

lemma close : √(8*p.s) ≤ 1/100 := by
  have hs : p.s ≤ 1/10^6 := by
    rw [s,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((le_mul_of_one_le_right (by norm_num) p.g_one).trans
        (le_self_pow₀ (by linarith only [p.g_one]) (by decide)))
  exact sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hs]⟩

structure Loop (p : Plan t) (m : ℕ) : Prop where
  slack : Slack p.K p.σ
  degree : 1 ≤ m
  reg : (2+log 3+log (2*p.D)+1/p.σ)^t.G ≤ log p.K
  powers : regSize p.D (p.Q m) p.σ ^ t.G ≤ log p.K
  qsmall : (p.Q m:ℝ)*tiny p.K p.σ ≤ 1
  lower : (2+p.D/rate+log (2+log p.K))^t.H ≤ log (copiesAt m:ℝ)
  upper : (2+p.D/rate+log (copiesAt m:ℝ))^t.H ≤ log p.K
  ticket : ∀ j : Index p.J, 3*(copiesAt m:ℝ)^(j.val.val^t.A) ≤ p.price m j
  price_le : ∀ j : Index p.J, p.price m j ≤ p.cap
  cost : 32*(p.rounds:ℝ)*tiny p.K p.σ ≤ 1

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Witness
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity
variable {t : Tools} {p : Plan t} {m i : ℕ} {a : ℝ}
  {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
  {μ ν : Law X} {v : Signal ν V}

lemma scalar_weaken {u : X → U → ℝ} {K a b : ℝ}
    (h : Scalar μ K a u) (hk : 1 ≤ K) (hle : b ≤ a) : Scalar μ K b u := by
  intro A hA t ht
  refine (h A hA t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  exact mul_le_mul_of_nonneg_right (neg_le_neg (rpow_le_rpow_of_exponent_le hk hle))
    (sq_nonneg _)

def LowGap (v : Signal ν V) (m : ℕ) : Prop :=
  v.H - (v.copies (copiesAt m)).H/copiesAt m ≤ 1.30*log (copiesAt m:ℝ)

namespace Plan
variable {u : X → U → ℝ} {h : History X U p.J}

abbrev Account (p : Plan t) (m : ℕ) (μ : Law X) (u : X → U → ℝ)
    (h : History X U p.J) (i : ℕ) : Prop :=
  h.Valid μ u (p.price m) (p.width m (Fintype.card U))
    (p.companion m (Fintype.card U)) p.cap (tiny p.K p.σ) i

lemma Loop.price_tiny (q : p.Loop m) (j : Index p.J) :
    tiny p.K p.σ ≤ (p.price m j)⁻¹ := by
  have hp := zero_lt_one.trans_le (p.price_ge q.degree j)
  rw [← one_div,le_div_iff₀ hp,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ q.slack.lpos.le) q.cost
  have hi : p.cap^2 ≤ (p.rounds:ℝ) := by
    rw [rounds,Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [(q.price_le j).trans (le_self_pow₀ p.cap_one (by decide : 2 ≠ 0)),hi,hp]

lemma Loop.inverse_cost (q : p.Loop m) {j : Index p.J} :
    3*(p.price m j)⁻¹ ≤ 1/(copiesAt m:ℝ)^(j.val.val^t.A) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast q.degree
  have hn : 0 < (copiesAt m:ℝ) := (rpow_pos_of_pos hm _).trans_le (Nat.le_ceil _)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (zero_lt_one.trans_le (p.price_ge q.degree j))
    (by positivity),one_mul]
  exact q.ticket j

lemma Loop.dimensions (q : p.Loop m) (hd : Fintype.card V ≤ Fintype.card U)
    (j : Index p.J) :
    (Fintype.card V:ℝ)^(1/(j.val.val:ℝ))*(copiesAt m:ℝ)^(j.val.val^t.A) ≤
      p.width m (Fintype.card U) j := by
  exact mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) (by positivity))
    (by linarith only [q.ticket j,p.price_ge q.degree j]) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in

theorem Loop.witness (q : p.Loop m) (ha : 0.09 ≤ a)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hg : ¬LowGap v m)
    {D : Matrix V U ℝ} {w : ℝ}
    (hd : Fintype.card V ≤ Fintype.card U) (hD : Op D 1) (hw : 1/2 ≤ w)
    (he : Bdd ν (v.v - fun x => w⁻¹ • (D *ᵥ (u - h.total) x)) (tiny p.K p.σ))
    (hh : p.Account m ν u h i) :
    ∃ (ρ : Law X) (h' : History X U p.J),
      Shift ν ρ (p.K^(3*rate)) ∧ p.Account m ρ u h' (i+1) := by
  have hk := q.slack
  have hV : 0 < (Fintype.card V:ℝ) := (rpow_pos_of_pos p.k0 _).trans_le hv.lower
  have hp : ∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(copiesAt m:ℝ)^((2+p.D/rate)^t.B)⌉₊ →
      Scalar ν p.K rate (v.copies j).v := by
    intro j hj hj'
    exact scalar_weaken (hv.powers _ hj hj') p.k1
      (by unfold rate; linarith only [hk.le,ha])
  obtain ⟨ρ,hρ,j,hj,hj',L,R,hL,hR,F,hF,hL',hR',hmarg,f,g,hf,hg',hpair⟩ :=
    t.inverse v p.hk p.d1 (by norm_num [rate]) (by norm_num [rate]) q.lower q.upper
      ((rpow_le_rpow_of_exponent_le p.k1 (by norm_num [rate] : rate/2000 ≤ rate)).trans
        hv.lower) hv.dim hv.iso hp (lt_of_not_ge hg)
  let l : Index p.J := ⟨⟨j,Nat.lt_succ_of_le (p.jle hj')⟩,hj⟩
  have hc := p.price_ge q.degree l
  have hc₀ := zero_lt_one.trans_le hc
  have hρ' : Shift ν ρ (p.K^(3*rate)) := hρ
  have hext : ∀ τ, Flat τ u (tiny p.K p.σ) → External τ u (Dᵀ * F) (3*tiny p.K p.σ) :=
    fun _ hτ => outerAux_map hk hD hF hd hV hτ hv.flat hmarg
  have hsmall := (hD.transpose.on_right (Op.of_small hF)).small
  have hs := q.dimensions hd l
  have hb := Piece.block_valid hsmall hf hg' (inv_nonneg.mpr hc₀.le) (inv_le_one_of_one_le₀ hc)
    (hL'.trans hs)
    (hR'.trans (mul_le_mul (Nat.cast_le.mpr hd) hs (by positivity) (Nat.cast_nonneg _))) hext
  refine ⟨ρ,_,hρ',(hh.shift hρ').extend hb hc₀ (q.price_le l) ?_⟩
  intro x hx
  refine History.block_energy hsmall (hf x hx) (hg' x hx) (inv_nonneg.mpr hc₀.le) ?_
  exact witness_pair hF (hf x hx) (hg' x hx) hw (inv_nonneg.mpr hc₀.le)
    ((he x (hρ'.support hx)).trans (q.price_tiny l))
    ((q.inverse_cost (j := l)).trans (hpair x hx))

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Residual
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity
variable {t : Tools} {p : Plan t} {m i : ℕ} {a : ℝ}
  {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
  {μ ν ρ : Law X} {u : Signal μ U} {v : Signal ν V}

namespace Plan

def toll (p : Plan t) (a : ℝ) := 8*p.K^(a-3*p.σ)

def mismatch (p : Plan t) := tiny p.K p.σ + 2*√(8*p.s)

def Terminal (p : Plan t) (a : ℝ) (m : ℕ) (u : Signal μ U) : Prop :=
  ∃ (ν : Law X) (V : Type) (_ : Fintype V) (v : Signal ν V) (A : Matrix V U ℝ),
    Shift μ ν (p.K^(a-2*p.σ)/2) ∧ Ready v p.K p.D p.σ a (p.Q m) ∧ LowGap v m ∧
    Op A 2 ∧ Bdd ν (v.v - fun x => A *ᵥ u.v x) p.mismatch

def Fitted (p : Plan t) (a : ℝ) (m : ℕ) (u : Signal μ U) : Prop :=
  ∃ (ν : Law X) (h : History X U p.J) (i : ℕ), Shift μ ν (p.K^(a-2*p.σ)/2) ∧
    p.Account m ν u.v h i ∧ ∀ x, 0 < ν x → 8*p.s ≤ vnorm (h.total x)^2

lemma Loop.toll_bound (q : p.Loop m) {i : ℕ} (hi : i ≤ p.rounds) (a : ℝ) :
    (i:ℝ)*p.toll a ≤ p.K^(a-2*p.σ)/2 := by
  have hi' : (i:ℝ) ≤ p.rounds := by exact_mod_cast hi
  have hc : 16*(i:ℝ)*tiny p.K p.σ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ q.slack.lpos.le).trans q.cost
    linarith only [hi',Nat.cast_nonneg (α := ℝ) i]
  have hh := q.slack.pay hc (by linarith : a-3*p.σ+p.σ ≤ a-2*p.σ)
  unfold toll
  linarith only [hh]

lemma Loop.mark_shift (q : p.Loop m) (ha : 0.09 ≤ a)
    (h : Shift μ ν ((i:ℝ)*p.toll a)) (hi : i+1 ≤ p.rounds) (hρ : Shift ν ρ 1) :
    Shift μ ρ (p.K^(a-2*p.σ)/2) := by
  apply h.step hρ
  refine le_trans ?_ (q.toll_bound hi a)
  rw [Nat.cast_add,Nat.cast_one,toll]
  linarith only [one_le_rpow p.k1 (by linarith only [q.slack.le,ha] : 0 ≤ a-3*p.σ)]

lemma Loop.attempt (q : p.Loop m) (ha : 0.09 ≤ a) (i : ℕ) :
    ((i:ℝ)*p.toll a + 1) + 4*p.K^(a-3*p.σ) + p.K^(3*rate) ≤
      ((i+1:ℕ):ℝ)*p.toll a := by
  rw [Nat.cast_add,Nat.cast_one,toll]
  linarith only [one_le_rpow p.k1 (by linarith only [q.slack.le,ha] : 0 ≤ a-3*p.σ),
    rpow_le_rpow_of_exponent_le p.k1
      (by unfold rate; linarith only [q.slack.le,ha] : 3*rate ≤ a-3*p.σ)]

lemma terminal_bound {A : Matrix V U ℝ} {w : ℝ} {r : X → U → ℝ}
    (hA : Op A 1) (hw : 1/2 ≤ w) (hr : Bdd ν (r-u.v) √(8*p.s))
    (he : Bdd ν (v.v - fun x => w⁻¹ • (A *ᵥ r x)) (tiny p.K p.σ)) :
    Op (w⁻¹ • A) 2 ∧ Bdd ν (v.v - fun x => (w⁻¹ • A) *ᵥ u.v x) p.mismatch := by
  have hp : 0 < w := by linarith
  have hb : Op (w⁻¹ • A) 2 := (hA.scale (inv_nonneg.mpr hp.le)).mono
    (by rw [mul_one,inv_le_iff_one_le_mul₀ hp]; linarith)
  refine ⟨hb,fun x hx => ?_⟩
  change vnorm (v.v x - (w⁻¹ • A) *ᵥ u.v x) ≤ _
  rw [← sub_add_sub_cancel (v.v x) ((w⁻¹ • A) *ᵥ r x)]
  refine (vnorm_add _ _).trans (add_le_add ?_ ?_)
  · rw [smul_mulVec]
    exact he x hx
  rw [← mulVec_sub]
  exact hb.eval (hr x hx)

set_option maxHeartbeats 800000 in
theorem Loop.finish (q : p.Loop m) (hu : Input u p.K p.D p.σ a)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) : p.Terminal a m u ∨ p.Fitted a m u := by
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ p.rounds) :
      ∃ (ν : Law X) (b : History X U p.J), Shift μ ν ((i:ℝ)*p.toll a) ∧
        p.Account m ν u.v b i := by
    induction i with
    | zero =>
      exact ⟨μ,History.initial X U p.J,by simpa using Shift.refl μ,
        History.initial_valid (signal_bdd u)⟩
    | succ i ih =>
      obtain ⟨ρ,b,hρ,hb⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨τ,hτ,ht⟩ := History.dichotomy (u := u.v) b ρ p.s
      have ht' := q.mark_shift ha hρ hi hτ
      rcases ht with ht|ht
      · exact (h.2 ⟨τ,b,i,ht',hb.shift hτ,ht⟩).elim
      obtain ⟨ν,V,hV,v,A,w,hν,hv,hd,hA,hw,_,he⟩ :=
        hu.mark q.slack t.reg p.hd ha ha' q.reg q.powers q.qsmall ht'
          (hb.residual.shift hτ) (ht.mono p.close)
      have hb' := (hb.shift hτ).shift hν
      by_cases hg : LowGap v m
      · obtain ⟨hA',he'⟩ := terminal_bound hA hw (ht.shift hν) he
        have hs := ((hρ.trans hτ).trans hν).mono
          (((le_add_of_nonneg_right (rpow_nonneg p.k0.le _)).trans (q.attempt ha i)).trans
            (q.toll_bound hi a))
        exact (h.1 ⟨ν,V,hV,v,_,hs,hv,hg,hA',he'⟩).elim
      obtain ⟨η,b',hη,hb''⟩ := q.witness ha hv hg hd hA hw he hb'
      exact ⟨η,b',((hρ.trans hτ).trans hν).step hη (q.attempt ha i),hb''⟩
  obtain ⟨_,_,_,hb⟩ := grow p.rounds le_rfl
  have hc := hb.count p.cap_pos
  rw [rounds,Nat.cast_add,Nat.cast_one] at hc
  linarith only [hc,Nat.le_ceil (p.cap^2)]

end Plan
end LogRank.TangentCoarse
end

-- LogRank.PowersBlocks.Spectral
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

structure Spectrum (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Mat ι
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  v : ι → ℝ
  nn : ∀ i, 0 ≤ v i

namespace Spectrum

variable (s : Spectrum ι)

def rot (g : ι → ℝ) := s.U * diagonal g * s.Uᵀ

def mat := s.rot s.v

def ofState (ρ : State ι) : Spectrum ι :=
  ⟨ρ.U,ρ.U_left,ρ.U_right,ρ.eigen,ρ.eigen_nonneg⟩

lemma ofState_mat (ρ : State ι) : (ofState ρ).mat = ρ.A := ρ.spectral

lemma transpose (g : ι → ℝ) : (s.rot g)ᵀ = s.rot g := by
  simp only [rot,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

lemma rot_mul (f g : ι → ℝ) : s.rot f * s.rot g = s.rot (fun i => f i * g i) := by
  rw [rot,rot,rot,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ s.Uᵀ,
    s.left,Matrix.mul_one,Matrix.mul_assoc s.U,diagonal_mul_diagonal]

lemma rot_trace (f : ι → ℝ) : (s.rot f).trace = ∑ i, f i := by
  rw [rot,trace_mul_cycle,s.left,one_mul,trace_diagonal]

lemma rot_one : s.rot (fun _ => 1) = 1 := by rw [rot,diagonal_one,Matrix.mul_one,s.right]

lemma rot_zero : s.rot (fun _ => 0) = 0 := by simp [rot]

lemma rot_sum (g : α → ι → ℝ) : (∑ a, s.rot (g a)) = s.rot (fun i => ∑ a, g a i) := by
  simp only [rot,← Matrix.sum_mul,← Matrix.mul_sum]
  have he : (∑ a, diagonal (g a)) = diagonal (fun i => ∑ a, g a i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply]
    simp [Matrix.sum_apply,h]
  rw [he]

lemma change (f : ι → ℝ) : s.Uᵀ * s.rot f * s.U = diagonal f := by
  rw [rot,← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,one_mul,
    Matrix.mul_assoc,s.left,Matrix.mul_one]

lemma trace : s.mat.trace = ∑ i, s.v i := s.rot_trace _

lemma unit (i : ι) : s.U.col i ⬝ᵥ s.U.col i = 1 := by
  rw [← quad_one,quad_col,Matrix.mul_one,s.left,one_apply_eq]

lemma value (i : ι) : quad s.mat (s.U.col i) = s.v i := by
  rw [quad_col,mat,s.change,diagonal_apply_eq]

lemma qrot (f : ι → ℝ) (x : ι → ℝ) :
    quad (s.rot f) x = ∑ i, f i * ((s.Uᵀ *ᵥ x) i)^2 := by
  have h := quad_compress s.Uᵀ (diagonal f) x
  rw [transpose_transpose] at h
  rw [rot,h,quad,dotProduct]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

lemma squares (x : ι → ℝ) : (∑ i, ((s.Uᵀ *ᵥ x) i)^2) = x ⬝ᵥ x := by
  simpa only [s.rot_one,one_mul,quad_one] using (s.qrot (fun _ => 1) x).symm

def ofPSD (a : Mat ι) (h : a.PosSemidef) : Spectrum ι where
  U := h.isHermitian.eigenvectorUnitary
  left := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  right := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  v := h.isHermitian.eigenvalues
  nn := by
    intro i
    rw [Matrix.IsHermitian.eigenvalues_eq]
    exact h.dotProduct_mulVec_nonneg _

lemma ofPSD_mat (a : Mat ι) (h : a.PosSemidef) : (ofPSD a h).mat = a := by
  rw [mat,rot,← conjTranspose_eq_transpose_of_trivial]
  exact (h.isHermitian.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

end Spectrum

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Bands
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Spectrum
variable (s : Spectrum ι) [DecidableEq α] (f : ι → α)

def band (a : α) := s.rot (fun i => if f i = a then 1 else 0)

def measure : Measurement α ι where
  F := s.band f
  symm _ := s.transpose _
  idem a := by
    rw [band,s.rot_mul]
    exact congrArg s.rot (funext fun i => by by_cases h : f i = a <;> simp [h])
  orth a b h := by
    rw [band,band,s.rot_mul,← s.rot_zero]
    exact congrArg s.rot (funext fun i => by
      by_cases he : f i = a
      · simp [he,h]
      simp [he])
  total := by
    simp only [band]
    rw [s.rot_sum,← s.rot_one]
    exact congrArg s.rot (funext fun i => by simp)

omit [Fintype α]

lemma band_mat (a : α) : s.band f a * s.mat =
    s.rot (fun i => if f i = a then s.v i else 0) := by
  rw [band,mat,s.rot_mul]
  exact congrArg s.rot (funext fun i => by simp [ite_mul])

lemma trace_band (a : α) : (s.band f a * s.mat).trace =
    ∑ i, if f i = a then s.v i else 0 := by rw [s.band_mat,s.rot_trace]

lemma quad_band (a : α) (x : ι → ℝ) : quad (s.band f a) x =
    ∑ i, if f i = a then ((s.Uᵀ *ᵥ x) i)^2 else 0 := by
  rw [band,s.qrot]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

lemma le_band (a : α) (x : ι → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, f i = a → 1 ≤ u * s.v i) :
    quad (s.band f a) x ≤ u * quad s.mat x := by
  rw [s.quad_band,mat,s.qrot,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  by_cases he : f i = a
  · rw [ite_eq_left he]
    exact le_mul_of_one_le_left (sq_nonneg _) (h i he)
  rw [ite_eq_right he]
  exact mul_nonneg (mul_nonneg hu (s.nn i)) (sq_nonneg _)

lemma band_sandwich (a : α) (x : ι → ℝ) {u : ℝ}
    (h : ∀ i, f i = a → s.v i ≤ u) :
    quad s.mat (s.band f a *ᵥ x) ≤ u * quad (s.band f a) x := by
  rw [← quad_compress,show (s.band f a)ᵀ = s.band f a from s.transpose _,s.band_mat,band,s.rot_mul,s.qrot,s.qrot,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : f i = a
  · simp only [he,ite_true,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_right (h i he) (sq_nonneg _)
  simp [he]

lemma commute {Q : Mat ι} (h : Q * s.mat = s.mat * Q) (g : ℝ → ℝ) :
    Q * s.rot (g ∘ s.v) = s.rot (g ∘ s.v) * Q := by
  let W := s.Uᵀ * Q * s.U
  have hm : W * diagonal s.v = diagonal s.v * W := by
    have he := congrArg (fun M => s.Uᵀ * M * s.U) h
    have hv : s.U * diagonal s.v = s.mat * s.U := by
      rw [mat,rot,Matrix.mul_assoc _ s.Uᵀ,s.left,Matrix.mul_one]
    have hu : diagonal s.v * s.Uᵀ = s.Uᵀ * s.mat := by
      rw [mat,rot,← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,one_mul]
    unfold W
    rw [Matrix.mul_assoc,hv,← Matrix.mul_assoc,Matrix.mul_assoc s.Uᵀ Q s.mat]
    simpa only [Matrix.mul_assoc] using (show s.Uᵀ * (Q * s.mat) * s.U =
      diagonal s.v * (s.Uᵀ * Q * s.U) by
      rw [← Matrix.mul_assoc (diagonal s.v),← Matrix.mul_assoc (diagonal s.v),hu]
      simpa only [Matrix.mul_assoc] using he)
  have hm' : W * diagonal (g ∘ s.v) = diagonal (g ∘ s.v) * W := by
    ext i j
    have he := congrArg (fun M : Mat ι => M i j) hm
    simp only [mul_diagonal,diagonal_mul] at he ⊢
    rw [mul_comm (s.v i)] at he
    rw [mul_comm ((g ∘ s.v) i)]
    by_cases hz : W i j = 0
    · rw [hz,zero_mul,zero_mul]
    exact congrArg (fun z => W i j * g z) (mul_left_cancel₀ hz he)
  have hh := congrArg (fun M => s.U * M * s.Uᵀ) hm'
  dsimp only [W] at hh
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,s.right,one_mul] at hh
  simpa only [rot,Matrix.mul_assoc,s.right,Matrix.mul_one] using hh

end Spectrum
end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Follow
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

structure Follow (Q : Measurement α ι) (β : Type) [Fintype β] where
  M : α → Measurement β ι
  comm : ∀ j a, Q.F j * (M j).F a = (M j).F a * Q.F j

namespace Follow
variable {Q : Measurement α ι} (S : Follow Q β)

def op (a : β) := ∑ j, Q.F j * (S.M j).F a

lemma sandwich (j : α) (a : β) :
    Q.F j * (S.M j).F a * Q.F j = Q.F j * (S.M j).F a := by
  rw [S.comm,Matrix.mul_assoc,Q.idem]

lemma op_mul (a b : β) :
    S.op a * S.op b = ∑ j, Q.F j * ((S.M j).F a * (S.M j).F b) := by
  rw [op,op,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,sum_eq_single j]
  · rw [← Matrix.mul_assoc,S.sandwich,Matrix.mul_assoc]
  · intro k _ hk
    rw [S.comm j,← Matrix.mul_assoc,Matrix.mul_assoc _ (Q.F j),Q.orth _ _ hk.symm,
      Matrix.mul_zero,Matrix.zero_mul]
  simp

def result : Measurement β ι where
  F := S.op
  symm a := by
    rw [op,transpose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [transpose_mul,(S.M j).symm,Q.symm,S.comm]
  idem a := by rw [S.op_mul]; simp only [Measurement.idem,op]
  orth a b h := by
    rw [S.op_mul]
    exact sum_eq_zero fun j _ => by rw [(S.M j).orth _ _ h, Matrix.mul_zero]
  total := by
    unfold op
    rw [sum_comm]
    simp only [← Matrix.mul_sum,Measurement.total,Matrix.mul_one]

lemma mass (ρ : State ι) (a : β) : S.result.mass ρ a =
    ∑ j, ((S.M j).F a * (Q.F j * ρ.A * Q.F j)).trace := by
  change (S.op a * ρ.A).trace = _
  rw [op,Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc _ _ (Q.F j),← Matrix.mul_assoc _ _ ρ.A,trace_mul_comm _ (Q.F j),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,S.sandwich]

lemma quad_op (x : ι → ℝ) (a : β) : quad (S.result.F a) x =
    ∑ j, quad ((S.M j).F a) (Q.F j *ᵥ x) := by
  change quad (S.op a) x = _
  rw [op,quad_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← quad_compress,Q.symm,S.sandwich]

end Follow

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Compression
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Compression
variable (ρ : State ι) (Q : Measurement α ι)

def block (j : α) := Q.F j * ρ.A * Q.F j

lemma psd (j : α) : (block ρ Q j).PosSemidef := by
  have hh := ρ.psd.conjTranspose_mul_mul_same (Q.F j)
  rw [conjTranspose_eq_transpose_of_trivial,Q.symm] at hh
  exact hh

def spec (j : α) := Spectrum.ofPSD _ (psd ρ Q j)

lemma spec_mat (j : α) : (spec ρ Q j).mat = block ρ Q j := Spectrum.ofPSD_mat _ _

lemma block_quad (j : α) (x : ι → ℝ) : quad (block ρ Q j) x = quad ρ.A (Q.F j *ᵥ x) := by
  rw [← quad_compress,Q.symm,block]

lemma block_comm (j : α) : Q.F j * (spec ρ Q j).mat = (spec ρ Q j).mat * Q.F j := by
  rw [spec_mat,block,← Matrix.mul_assoc,← Matrix.mul_assoc,Q.idem,Matrix.mul_assoc _ (Q.F j),
    Q.idem]

lemma mass (j : α) : ∑ i, (spec ρ Q j).v i = Q.mass ρ j := by
  rw [← Spectrum.trace,spec_mat,block,trace_mul_comm _ (Q.F j),← Matrix.mul_assoc,Q.idem]
  rfl

lemma total : ∑ j, ∑ i, (spec ρ Q j).v i = 1 := by
  simp_rw [mass]
  exact Q.mass_total ρ

def law : Law (α × ι) where
  mass p := (spec ρ Q p.1).v p.2
  nn p := (spec ρ Q p.1).nn _
  total := by rw [Fintype.sum_prod_type]; exact total ρ Q

lemma law_apply (j : α) (i : ι) : law ρ Q (j,i) = (spec ρ Q j).v i := rfl

variable [DecidableEq β] (g : α → ℝ → β)

def decision : Follow Q β where
  M j := (spec ρ Q j).measure (g j ∘ (spec ρ Q j).v)
  comm j b := (spec ρ Q j).commute (block_comm ρ Q j) (fun t => if g j t = b then 1 else 0)

def test := (decision ρ Q g).result

lemma test_mass (b : β) : (test ρ Q g).mass ρ b =
    ∑ j, ∑ i, if g j ((spec ρ Q j).v i) = b then (spec ρ Q j).v i else 0 := by
  rw [test,Follow.mass]
  refine sum_congr rfl fun j _ => ?_
  rw [← block,← spec_mat]
  exact (spec ρ Q j).trace_band (g j ∘ (spec ρ Q j).v) b

lemma test_law : (test ρ Q g).law ρ = (law ρ Q).push (fun p => g p.1 ((law ρ Q) p)) := by
  apply Law.ext
  intro b
  rw [Law.push_apply,Law.E,Fintype.sum_prod_type]
  refine (test_mass ρ Q g b).trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_)
  by_cases h : g j ((spec ρ Q j).v i) = b <;> simp [law_apply,h]

lemma test_quad (b : β) (x : ι → ℝ) (c : α → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (he : ∀ j t, 0 ≤ t → g j t = b → 1 ≤ c j * t) :
    quad ((test ρ Q g).F b) x ≤ ∑ j, c j * quad (block ρ Q j) x := by
  rw [test,Follow.quad_op]
  refine sum_le_sum fun j _ => ?_
  refine ((spec ρ Q j).le_band (g j ∘ (spec ρ Q j).v) b (Q.F j *ᵥ x) (hc j)
    (fun i => he j _ ((spec ρ Q j).nn i))).trans_eq ?_
  rw [spec_mat,block_quad,block_quad,mulVec_mulVec,Q.idem]

end Compression
end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Bessel
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

lemma bessel {C : Matrix ι κ ℝ} {w : ι → ℝ} (h : C * Cᵀ = diagonal w) (k : κ) :
    (∑ i, (C i k)^2 / w i) ≤ 1 := by
  let d := diagonal (fun i => (w i)⁻¹)
  let P := Cᵀ * d * C
  have he : d * diagonal w * d = d := by
    unfold d
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by by_cases h : w i = 0 <;> simp [h])
  have hs : Pᵀ = P := by
    simp only [P,d,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  have hi : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ C Cᵀ,h,Matrix.mul_assoc Cᵀ,
      Matrix.mul_assoc Cᵀ,he]
  have hp : P k k ≤ 1 := by
    have ho : 0 ≤ (1-P) k k := (contractive_of_projection hs hi).2.diag_nonneg
    change 0 ≤ (1 : Mat κ) k k - P k k at ho
    rw [one_apply_eq] at ho
    exact sub_nonneg.mp ho
  refine le_trans (le_of_eq ?_) hp
  unfold P d
  rw [sandwich_diag]
  exact sum_congr rfl fun i _ => div_eq_inv_mul _ _

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.TraceWeights
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Compression

variable (ρ : State ι) (Q : Measurement α ι)

def root := ρ.U * diagonal (fun i => √(ρ.eigen i))

lemma root_outer : root ρ * (root ρ)ᵀ = ρ.A := by
  unfold root
  rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc ρ.U,
    diagonal_mul_diagonal]
  simp only [← sq,sq_sqrt (ρ.eigen_nonneg _),ρ.spectral]

lemma root_inner : (root ρ)ᵀ * root ρ = diagonal ρ.eigen := by
  unfold root
  rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc _ ρ.Uᵀ,
    ρ.U_left,Matrix.mul_one,diagonal_mul_diagonal]
  simp only [← sq,sq_sqrt (ρ.eigen_nonneg _)]

def coeff (j : α) := (spec ρ Q j).Uᵀ * Q.F j * root ρ

lemma outer (j : α) :
    coeff ρ Q j * (coeff ρ Q j)ᵀ = diagonal (spec ρ Q j).v := by
  rw [coeff,transpose_mul,transpose_mul,transpose_transpose,Q.symm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (root ρ),root_outer]
  have he := (spec ρ Q j).change (spec ρ Q j).v
  rw [← Spectrum.mat,spec_mat,block] at he
  simpa only [Matrix.mul_assoc] using he

lemma inner (j : α) :
    (coeff ρ Q j)ᵀ * coeff ρ Q j = (root ρ)ᵀ * Q.F j * root ρ := by
  simp only [coeff,transpose_mul,transpose_transpose,Q.symm,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (spec ρ Q j).U,Spectrum.right,Matrix.mul_one,
    Matrix.mul_assoc _ (Q.F j) (Q.F j),Q.idem]

def wt (z : α × ι) (i : ι) := (coeff ρ Q z.1 z.2 i)^2

lemma row (z : α × ι) : ∑ i, wt ρ Q z i = law ρ Q z := by
  obtain ⟨j,k⟩ := z
  have he := congrArg (fun M : Mat ι => M k k) (outer ρ Q j)
  simp only [Matrix.mul_apply,transpose_apply,diagonal_apply_eq,← sq] at he
  exact he

lemma column (i : ι) : ∑ z, wt ρ Q z i = ρ.eigen i := by
  have hi (j) : ∑ t, wt ρ Q (j,t) i = ((root ρ)ᵀ * Q.F j * root ρ) i i := by
    rw [← inner,Matrix.mul_apply]
    exact sum_congr rfl fun t _ => by rw [transpose_apply]; exact sq _
  rw [Fintype.sum_prod_type]
  simp_rw [hi]
  rw [← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,Q.total,Matrix.mul_one,
    root_inner,diagonal_apply_eq]

lemma column_div (i : ι) : ∑ z, wt ρ Q z i / law ρ Q z ≤ (Fintype.card α:ℝ) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) (g := fun _ : α => (1:ℝ))
    (fun j _ => bessel (outer ρ Q j) i)).trans_eq ?_
  simp

end Compression
end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Pinching
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law

lemma log_column_bound {x y w b : ℝ} (hw : 0 ≤ w) (hx : w ≤ x) (hy : w ≤ y) (hb : 0 < b) :
    w * ((log x - log b) - log y) ≤ x/b * (w/y) - w := by
  rcases hw.eq_or_lt with hw|hw
  · simp [← hw]
  have hx' := hw.trans_le hx
  have hy' := hw.trans_le hy
  have hl := log_le_sub_one_of_pos (div_pos (div_pos hx' hb) hy')
  rw [log_div (div_pos hx' hb).ne' hy'.ne',log_div hx'.ne' hb.ne'] at hl
  refine (mul_le_mul_of_nonneg_left hl hw.le).trans_eq ?_
  ring

lemma entropy_of_overlap (p : Law α) (q : Law β) (w : β → α → ℝ)
    (hn : ∀ z i, 0 ≤ w z i) (hc : ∀ i, ∑ z, w z i = p i)
    (hr : ∀ z, ∑ i, w z i = q z)
    {b : ℝ} (hb : 0 < b) (hk : ∀ i, ∑ z, w z i / q z ≤ b) :
    q.H ≤ p.H + log b := by
  have step (i) : p i * (log (p i) - log b) ≤ ∑ z, w z i * log (q z) := by
    have h₀ (z) := log_column_bound (hn z i)
      ((single_le_sum (fun z _ => hn z i) (mem_univ z)).trans_eq (hc i))
      ((single_le_sum (fun i _ => hn z i) (mem_univ i)).trans_eq (hr z)) hb
    have hf := sum_le_sum (s := univ) fun z _ => h₀ z
    simp only [mul_sub (w _ i) (log (p i) - log b),sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,hc] at hf
    have ht := mul_le_mul_of_nonneg_left (hk i) (div_nonneg (p.nn i) hb.le)
    rw [div_mul_cancel₀ _ hb.ne'] at ht
    linarith only [hf,ht]
  have ht := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_comm (f := fun i z => w z i * log (q z))] at ht
  simp_rw [← Finset.sum_mul,hr] at ht
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,p.total,one_mul] at ht
  unfold Law.H Law.E
  linarith only [ht]

namespace Compression

theorem entropy (ρ : State ι) (Q : Measurement α ι) :
    (law ρ Q).H ≤ ρ.H + log (Fintype.card α:ℝ) := by
  obtain ⟨j,_⟩ := (Q.law ρ).exists_pos
  have hp : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨j⟩
  exact entropy_of_overlap ρ.spectrum (law ρ Q) (wt ρ Q) (fun _ _ => sq_nonneg _)
    (column ρ Q) (row ρ Q) (Nat.cast_pos.mpr hp) (column_div ρ Q)

end Compression
end LogRank.PowersBlocks
end
