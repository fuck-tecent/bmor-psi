import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Conjectures.LogRank.SzQuarter.Part05

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.PowersRegular.Minimum
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

structure Optimal (p₀ p : Law X) (a : X → ι → ℝ) (η β : ℝ) : Prop where
  ac : p.AC p₀
  value : ∀ q : Law X, q.AC p₀ →
    p.KL p₀ + β * log (ridge a p η).det ≤ q.KL p₀ + β * log (ridge a q η).det

theorem exists_optimal (p₀ : Law X) (a : X → ι → ℝ) (hη : 0 < η) (β : ℝ) :
    ∃ p, Optimal p₀ p a η β := by
  let S := (Set.Icc (0 : X → ℝ) 1 ∩ {u | ∑ x, u x = 1}) ∩ ⋂ x, ⋂ _ : p₀ x = 0, {p : X → ℝ | p x = 0}
  have hs : IsCompact S := (isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)).inter_right
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const)
  have mem {q : Law X} (hq : q.AC p₀) : q.mass ∈ S := by
    refine ⟨⟨⟨q.nn,q.le_one⟩,q.total⟩,Set.mem_iInter₂.mpr fun x hx => ?_⟩
    exact le_antisymm (le_of_not_gt fun hp => (hq x hp).ne' hx) (q.nn x)
  let f (u : X → ℝ) :=
    (∑ x, u x * (log (u x) - log (p₀ x))) + β * log (ridge a u η).det
  have hf : ContinuousOn f S := by
    have h₁ : Continuous fun u : X → ℝ => ∑ x, u x * (log (u x) - log (p₀ x)) := by
      refine continuous_finsetSum _ fun x _ => ?_
      simp only [mul_sub]
      exact (Real.continuous_mul_log.comp (continuous_apply x)).sub
        ((continuous_apply x).mul continuous_const)
    have h₂ : Continuous fun u => ridge a u η := by
      exact continuous_const.add (continuous_finsetSum _ fun x _ =>
        (continuous_apply x).smul continuous_const)
    have h₃ : ContinuousOn (fun u => log (ridge a u η).det) S :=
      h₂.matrix_det.continuousOn.log fun u hu =>
        (ridge_pd a ⟨u,hu.1.1.1,hu.1.2⟩ hη).det_pos.ne'
    exact h₁.continuousOn.add (continuousOn_const.mul h₃)
  obtain ⟨u,hu,hm⟩ := hs.exists_isMinOn ⟨_,mem (AC.refl p₀)⟩ hf
  refine ⟨⟨u,hu.1.1.1,hu.1.2⟩,?_,fun _ hq => hm (mem hq)⟩
  intro x hx
  exact lt_of_le_of_ne (p₀.nn x) (fun he => hx.ne' (Set.mem_iInter₂.mp hu.2 x he.symm))

end LogRank.PowersRegular
end

-- LogRank.ScaleBalance.Minimum
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Entropy.Law

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

def face (p₀ : Law X) : Set (X → ℝ) :=
  (Set.Icc 0 1 ∩ {u | ∑ x, u x = 1}) ∩ ⋂ x, ⋂ _ : p₀ x = 0, {u | u x = 0}

lemma compact_face (p₀ : Law X) : IsCompact (face p₀) :=
  (isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)).inter_right
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const)

lemma mem_face (h : p.AC p₀) : p.mass ∈ face p₀ := by
  refine ⟨⟨⟨p.nn,p.le_one⟩,p.total⟩,Set.mem_iInter₂.mpr fun x hx => ?_⟩
  exact le_antisymm (le_of_not_gt fun hp => (h x hp).ne' hx) (p.nn x)

def distribution {u : X → ℝ} (h : u ∈ face p₀) : Law X :=
  ⟨u,h.1.1.1,h.1.2⟩

lemma distribution_ac {u : X → ℝ} (h : u ∈ face p₀) : (distribution h).AC p₀ :=
  fun x hx => lt_of_le_of_ne (p₀.nn x) (fun he => hx.ne' (Set.mem_iInter₂.mp h.2 x he.symm))

def ent (p₀ : Law X) (u : X → ℝ) := ∑ x, u x * (log (u x) - log (p₀ x))

lemma continuous_ent (p₀ : Law X) : Continuous (ent p₀) := by
  refine continuous_finsetSum _ fun x _ => ?_
  simp only [mul_sub]
  exact (Real.continuous_mul_log.comp (continuous_apply x)).sub
    ((continuous_apply x).mul continuous_const)

omit [Fintype X] [Fintype Y] in
lemma continuous_weighted (M : Matrix X Y ℝ) :
    Continuous (fun z : (X → ℝ) × (Y → ℝ) => weighted M z.1 z.2) := by
  refine continuous_matrix fun x y => ?_
  exact (((continuous_apply x).comp continuous_fst).sqrt.mul continuous_const).mul
    ((continuous_apply y).comp continuous_snd).sqrt

structure Optimal (M : Matrix X Y ℝ) (K : ℝ) (p₀ p : Law X) (q₀ q : Law Y) : Prop where
  row : p.AC p₀
  col : q.AC q₀
  minimize : ∀ (ρ : Law X) (ν : Law Y), ρ.AC p₀ → ν.AC q₀ →
    p.KL p₀ + q.KL q₀ + K * log (cost M p q) ≤
    ρ.KL p₀ + ν.KL q₀ + K * log (cost M ρ ν)

theorem exists_optimal (hm : ∀ x y, (M x y)^2 = 1) (K : ℝ) (p₀ : Law X) (q₀ : Law Y) :
    ∃ (p : Law X) (q : Law Y), Optimal M K p₀ p q₀ q := by
  let S := face p₀ ×ˢ face q₀
  let f (z : (X → ℝ) × (Y → ℝ)) :=
    ent p₀ z.1 + ent q₀ z.2 + K * log (nuclear (weighted M z.1 z.2))
  have hf : ContinuousOn f S := by
    refine (((continuous_ent _).comp continuous_fst).add
      ((continuous_ent _).comp continuous_snd)).continuousOn.add (continuousOn_const.mul ?_)
    exact (ScaleNuclear.continuous.comp (continuous_weighted M)).continuousOn.log
      fun _ hu => (lt_of_lt_of_le zero_lt_one
        (cost_bounds hm (distribution hu.1) (distribution hu.2)).1).ne'
  obtain ⟨z,hz,hl⟩ := ((compact_face p₀).prod (compact_face q₀)).exists_isMinOn
    ⟨(p₀.mass,q₀.mass),mem_face (AC.refl _),mem_face (AC.refl _)⟩ hf
  exact ⟨distribution hz.1,distribution hz.2,distribution_ac _,distribution_ac _,
    fun ρ ν hρ hν => hl (a := (ρ.mass,ν.mass)) ⟨mem_face hρ,mem_face hν⟩⟩

lemma Optimal.flip (h : Optimal M K p₀ p q₀ q) : Optimal Mᵀ K q₀ q p₀ p := by
  refine ⟨h.col,h.row,fun ν ρ hν hρ => ?_⟩
  rw [cost_flip,cost_flip,add_comm (q.KL _),add_comm (ν.KL _)]
  exact h.minimize _ _ hρ hν

lemma Optimal.row_KL (h : Optimal M K p₀ p q₀ q) (hm : ∀ x y, (M x y)^2 = 1)
    (hk : 0 ≤ K) (hr : (M.rank : ℝ) ≤ R) :
    p.KL p₀ ≤ K * log R := by
  have h₀ := h.minimize p₀ q₀ (AC.refl _) (AC.refl _)
  rw [show p₀.KL p₀ = 0 by simp only [KL,sub_self,E_const],
    show q₀.KL q₀ = 0 by simp only [KL,sub_self,E_const],zero_add,zero_add] at h₀
  have c := cost_bounds hm p₀ q₀
  have h₁ : cost M p₀ q₀ ≤ R := by nlinarith [c.1,c.2]
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log (by linarith [c.1]) h₁) hk
  have h₃ := mul_nonneg hk (log_nonneg (cost_bounds hm p q).1)
  linarith only [h₀,h₂,h₃,KL_nonneg h.col]

end LogRank.ScaleBalance
end

-- LogRank.ScaleBalance.Variation
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Entropy.Law PowersRegular

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

theorem entropy_tangent (p p₀ : Law X) (g : X → ℝ)
    (h : ∀ ρ : Law X, ρ.AC p → p.KL p₀ + p.E g ≤ ρ.KL p₀ + ρ.E g) :
    (∀ x, 0 < p x → log (p x) - log (p₀ x) + g x = p.KL p₀ + p.E g) ∧
    (∀ ρ : Law X, ρ.AC p → ρ.KL p + (p.KL p₀ + p.E g) = ρ.KL p₀ + ρ.E g) := by
  let f := fun x => log (p₀ x) - log (p x) - g x
  have he (ρ : Law X) (hρ : ρ.AC p) :
      ρ.KL (tilt p f) = ρ.KL p₀ + ρ.E g + log (Z p f) := by
    rw [KL_tilt _ _ hρ,KL,KL,← E_sub,← E_add]
    congr 1
    exact ρ.E_congr fun x _ => by dsimp only [f]; ring
  have hz : (tilt p f).KL (tilt p f) = 0 := by simp only [KL,sub_self,E_const]
  have hg := he (tilt p f) (tilt_AC p f)
  have hp : p = tilt p f := eq_of_KL_nonpos (AC_tilt p f)
    (by linarith only [hz,hg,h (tilt p f) (tilt_AC p f),he p (AC.refl _)])
  have hs : p.KL p₀ + p.E g + log (Z p f) = 0 := by
    rw [← he p (AC.refl p),← hp]
    simp only [KL,sub_self,E_const]
  constructor
  · intro x hx
    have hh := log_tilt p f x hx
    rw [← hp] at hh
    dsimp only [f] at hh
    linarith only [hs,hh]
  · intro ρ hρ
    have hh := he ρ hρ
    rw [← hp] at hh
    linarith only [hs,hh]

lemma Optimal.compare (h : Optimal M K p₀ p q₀ q) (hm : ∀ x y, (M x y)^2 = 1)
    (hk : 0 ≤ K) (hr : Represents M p q (cost M p q) s t) (hρ : ρ.AC p) :
    K * (1 - nuclear (sample ρ s * (sample q t)ᵀ)) ≤ ρ.KL p₀ - p.KL p₀ := by
  have hc := h.minimize ρ q (hρ.trans h.row) h.col
  have hl : 0 < cost M p q := lt_of_lt_of_le zero_lt_one (cost_bounds hm p q).1
  have hd := (hr.ac hρ (AC.refl _)).formula hl.le
  have ht : 0 < nuclear (sample ρ s * (sample q t)ᵀ) :=
    pos_of_mul_pos_right (by rw [← hd]; exact lt_of_lt_of_le zero_lt_one (cost_bounds hm ρ q).1) hl.le
  rw [hd,log_mul hl.ne' ht.ne'] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hk]

structure Variation (p₀ p : Law X) (K : ℝ) (s : X → V → ℝ)
    (q : Law Y) (t : Y → V → ℝ) : Prop where
  score : ∀ x, 0 < p x →
    log (p x) - log (p₀ x) + K/2 * vnorm (s x)^2 = p.KL p₀ + K/2
  deviation : ∀ ρ : Law X, ρ.AC p →
    K * (hs2 (sample ρ s) + 1 - 2 * nuclear (sample ρ s * (sample q t)ᵀ)) ≤
      2 * ρ.KL p

theorem Optimal.variation (h : Optimal M K p₀ p q₀ q) (hm : ∀ x y, (M x y)^2 = 1)
    (hk : 0 ≤ K) (hr : Represents M p q (cost M p q) s t)
    (hs : hs2 (sample p s) = 1) (ht : hs2 (sample q t) = 1) :
    Variation p₀ p K s q t := by
  let g := fun x => K/2 * vnorm (s x)^2
  have hg (ρ : Law X) : ρ.E g = K/2 * hs2 (sample ρ s) := by
    rw [sample_sq,← E_mul_left]
  have hg' : p.E g = K/2 := by rw [hg,hs,mul_one]
  have hmin (ρ : Law X) (hρ : ρ.AC p) : p.KL p₀ + p.E g ≤ ρ.KL p₀ + ρ.E g := by
    have hb := tangent (sample ρ s) (sample q t)
    rw [ht] at hb
    rw [hg',hg]
    linarith only [h.compare hm hk hr hρ,mul_le_mul_of_nonneg_left hb hk]
  obtain ⟨h₁,h₂⟩ := entropy_tangent p p₀ g hmin
  rw [hg'] at h₁
  refine ⟨h₁,fun ρ hρ => ?_⟩
  have hh := h₂ ρ hρ
  rw [hg',hg] at hh
  linarith only [hh,h.compare hm hk hr hρ]

end LogRank.ScaleBalance
end

-- LogRank.Heat.Noise
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {G : Type} [Fintype G] [AddCommGroup G] (w : Law G)

def shift (a : G) : Law G := w.push (fun x => x+a)

theorem shift_apply (a y : G) : w.shift a y = w (y-a) := by
  rw [shift,push_apply,E]
  simp only [← eq_sub_iff_add_eq,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem E_shift (a : G) (f : G → ℝ) : (w.shift a).E f = w.E (fun x => f (x+a)) :=
  w.E_push _ _

theorem KL_shift (a : G) :
    (w.shift a).KL w = w.E (fun x => log (w x) - log (w (x+a))) := by
  rw [KL,E_shift]
  simp only [shift_apply,add_sub_cancel_right]

theorem walk_walk (n t : ℕ) : (w.walk t).walk n = w.walk (n*t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [walk_succ,ih,Nat.succ_mul,walk_add,conv_comm]

theorem E_samples_sum_fin (n : ℕ) (f : G → ℝ) :
    (w.samples (Fin n)).E (fun x => f (∑ i, x i)) = (w.walk n).E f := by
  induction n generalizing f with
  | zero =>
    rw [walk_zero,atom_E]
    simp
  | succ n ih =>
    rw [E_samples_succ,walk_succ,E_conv]
    refine w.E_congr fun x _ => ?_
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact ih (fun y => f (x+y))

variable {I : Type} [Fintype I] [DecidableEq I]

theorem E_samples_sum (f : G → ℝ) :
    (w.samples I).E (fun x => f (∑ i, x i)) = (w.walk (Fintype.card I)).E f := by
  rw [← E_samples_sum_fin]
  let e := Fintype.equivFin I
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl G)) _ _ fun x => ?_
  simp only [samples_apply,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply]
  rw [e.symm.sum_comp x,e.symm.prod_comp (fun i => w (x i))]

theorem push_samples_sum (I : Type) [Fintype I] [DecidableEq I] :
    (w.samples I).push (fun x => ∑ i, x i) = w.walk (Fintype.card I) := by
  apply ext_E
  intro f
  rw [E_push,E_samples_sum]

def noisy (a : I → G) : Law (I → G) := tensor (fun i => w.shift (a i))

theorem noisy_shift (a : I → G) : w.noisy a = (w.samples I).shift a := by
  apply LogRank.Entropy.Law.ext; intro y
  simp only [noisy,tensor_apply,shift_apply,samples_apply,Pi.sub_apply]

theorem E_noisy (a : I → G) (f : (I → G) → ℝ) :
    (w.noisy a).E f = (w.samples I).E (fun y => f (y+a)) := by
  rw [noisy_shift,E_shift]

theorem noisy_pos (hw : ∀ x, 0 < w x) (a y : I → G) : 0 < w.noisy a y := by
  rw [noisy_shift,shift_apply,samples_apply]
  exact prod_pos fun _ _ => hw _

theorem push_noisy_sum (a : I → G) :
    (w.noisy a).push (fun x => ∑ i, x i) = (w.walk (Fintype.card I)).shift (∑ i, a i) := by
  apply ext_E
  intro f
  rw [E_push,E_noisy,E_shift]
  simp only [Pi.add_apply,sum_add_distrib]
  exact E_samples_sum w (fun z => f (z+∑ i, a i))

theorem KL_noisy (hw : ∀ x, 0 < w x) (a : I → G) :
    (w.noisy a).KL (w.samples I) = ∑ i, (w.shift (a i)).KL w :=
  KL_tensor _ (fun _ => w) (fun _ _ _ => hw _)

end Entropy.Law

namespace Heat.Kernel
open Entropy Entropy.Law

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η)
  {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem D_eq_KL (t : ℕ) (a : G) : W.D t a = ((W.p t).shift a).KL (W.p t) :=
  ((W.p t).KL_shift a).symm

theorem KL_noisy {t : ℕ} (ht : 1 ≤ t) (a : I → G) :
    ((W.p t).noisy a).KL ((W.p t).samples I) = ∑ i, W.D t (a i) := by
  rw [Law.KL_noisy _ (W.p_pos ht)]
  simp only [W.D_eq_KL]

end Heat.Kernel
end LogRank
end

-- LogRank.Heat.Rows
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

def p (n : ℕ) (q a : G) : ℝ :=
  η a * η.walk (n-1) (q-a) / η.walk n q

def b (n : ℕ) (q a c : G) : ℝ :=
  η a * η c * η.walk (n-2) (q-a-c) / η.walk n q

def F (n : ℕ) (u a : G) : ℝ := η.E fun z => p η n (u+z) a

def gap (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, |b η n q a c - p η n q a * p η n q c|

def J {I : Type} [Fintype I] (K : ℝ) (x : I → G) (a : G) : Finset I :=
  univ.filter fun i => F η (Fintype.card I) ((∑ j, x j) - x i) a < K ^ (-(1/50:ℝ))

def draw (I : Type) [Fintype I] [DecidableEq I] : Law ((I → G) × (I → G)) :=
  (η.samples I).joint (posterior (η.samples I) (fun x => ∑ i, x i))

variable (I : Type) [Fintype I] [DecidableEq I]

theorem E_draw (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E f = (η.samples I).E (fun x =>
      (posterior (η.samples I) (fun y => ∑ i, y i) x).E (fun y => f (x,y))) :=
  E_joint _ _ _

theorem draw_swap (x y : I → G) : draw η I (x,y) = draw η I (y,x) :=
  balance (η.samples I) (fun x => ∑ i, x i) x y

theorem coupling : Coupling η (draw η I) Prod.fst Prod.snd := by
  constructor
  · apply ext_E
    intro f
    rw [E_push,E_draw]
    simp
  · apply ext_E
    intro f
    rw [E_push,E_draw]
    exact E_posterior _ _ _
  · rintro ⟨x,y⟩ hxy
    let s (x : I → G) := ∑ i, x i
    have hx := pos_of_mul_pos_left hxy ((posterior (η.samples I) s x).nn y)
    have hy := pos_of_mul_pos_right hxy ((η.samples I).nn x)
    exact ((posterior_pos_iff (η.samples I) s hx y).mp hy).2.symm

end LogRank.Heat.Rows
end

-- LogRank.Heat.RowsPosterior
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] (η : Law G)
    [Fintype I] [DecidableEq I]

omit [AddCommGroup G] in
theorem E_update (i : I) (f : (I → G) → ℝ) :
    (η.samples I).E (fun x => η.E fun z => f (Function.update x i z)) =
      (η.samples I).E f :=
  (E_tensor_update (fun _ : I => η) i f).symm

theorem E_one_sum (i : I) (f : G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (∑ j, x j)) =
    η.E (fun a => (η.walk (Fintype.card I - 1)).E (fun t => f a (a+t))) := by
  let J := {j // j ≠ i}
  have hJ : Fintype.card J = Fintype.card I - 1 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq]
  rw [← hJ,← tensor_const,E_tensor_split _ i]
  refine η.E_congr fun a _ => ?_
  rw [← E_samples_sum (I := J)]
  refine (η.samples J).E_congr fun y _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply]
  congr 2
  exact sum_congr rfl fun j _ => by simp only [dite_eq_right j.property]

theorem E_two_sum {i j : I} (h : i ≠ j) (f : G → G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (x j) (∑ k, x k)) =
    η.E (fun a => η.E fun c => (η.walk (Fintype.card I - 2)).E fun t => f a c (a+(c+t))) := by
  let J := {k // k ≠ i}
  let v : J := ⟨j,h.symm⟩
  have hJ : Fintype.card J - 1 = Fintype.card I - 2 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun k => k = i),Fintype.card_subtype_eq]
    omega
  rw [← hJ,← tensor_const,E_tensor_split _ i]
  refine η.E_congr fun a _ => ?_
  rw [← E_one_sum η v (fun c t => f a c (a+t))]
  refine (η.samples J).E_congr fun y _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply,dite_eq_right h.symm]
  congr 2
  exact sum_congr rfl fun k _ => by simp only [dite_eq_right k.property]

theorem E_two {i j : I} (h : i ≠ j) (f : G → G → ℝ) :
    (η.samples I).E (fun x => f (x i) (x j)) = η.E (fun a => η.E (f a)) := by
  simpa using E_two_sum η h (fun a c _ => f a c)

theorem E_swap (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E (fun t => f (t.2,t.1)) = (draw η I).E f := by
  rw [E_draw,E_draw]
  exact Heat.E_swap _ _ (fun x y => f (y,x))

theorem E_perm (e : Equiv.Perm I) (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E (fun t => f (t.1,t.2 ∘ e)) = (draw η I).E f := by
  rw [E_draw,E_draw]
  refine (η.samples I).E_congr fun x hx =>
    Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl G)) _ _ fun y => ?_
  simp only [Equiv.arrowCongr_apply,Equiv.symm_symm,Equiv.refl_apply,
    posterior_apply _ _ hx,samples_apply,Function.comp_apply]
  rw [Equiv.sum_comp e y,Equiv.prod_comp e (fun i => η (y i))]
  rfl

theorem posterior_push {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    (μ : Law Ω) (S : Ω → A) (Z : Ω → B) {x : Ω} (hx : 0 < μ x) (b : B) :
    (posterior μ S x).push Z b =
      μ.E (fun y => if S y = S x then (if Z y = b then 1 else 0) else 0) / μ.push S (S x) := by
  rw [push_apply,posterior,E_condition _ _ (fiber_pos μ S hx),push_eq_prob]

theorem p_given_sum (i : I) {x : I → G} (hx : 0 < η.samples I x) (a : G) :
    (posterior (η.samples I) (fun y => ∑ j, y j) x).push (fun y => y i) a =
      p η (Fintype.card I) (∑ j, x j) a := by
  let q := ∑ j, x j
  rw [posterior_push _ _ _ hx,push_samples_sum,p]
  congr 1
  rw [E_one_sum η i (fun z t => if t = q then (if z = a then 1 else 0) else 0)]
  have hs (z t : G) : z + t = q ↔ t = q - z := by rw [add_comm,eq_sub_iff_add_eq]
  simp only [E,hs,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem b_given_sum {i j : I} (h : i ≠ j) {x : I → G} (hx : 0 < η.samples I x) (a c : G) :
    (posterior (η.samples I) (fun y => ∑ k, y k) x).push (fun y => (y i,y j)) (a,c) =
      b η (Fintype.card I) (∑ k, x k) a c := by
  let q := ∑ k, x k
  rw [posterior_push _ _ _ hx,push_samples_sum,b]
  congr 1
  simp only [Prod.mk.injEq,ite_and]
  rw [E_two_sum η h (fun z u t => if t = q then (if z = a then if u = c then 1 else 0 else 0) else 0)]
  have hs (z u t : G) : z + (u+t) = q ↔ t = q-z-u := by
    rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,add_comm z,add_comm u]
  simp only [E,hs,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  simp [q,← mul_assoc]

theorem E_p (j : I) (f : (I → G) → G → ℝ) :
    (draw η I).E (fun t => f t.1 (t.2 j)) =
    (η.samples I).E (fun x => ∑ a, p η (Fintype.card I) (∑ i, x i) a * f x a) := by
  rw [E_draw]
  refine (η.samples I).E_congr fun x hx => ?_
  rw [← E_push _ (fun y : I → G => y j) (f x),E]
  exact sum_congr rfl fun a _ => by rw [p_given_sum η j hx a]

theorem E_b {j k : I} (h : j ≠ k) (f : (I → G) → G → G → ℝ) :
    (draw η I).E (fun t => f t.1 (t.2 j) (t.2 k)) =
    (η.samples I).E (fun x => ∑ a, ∑ c, b η (Fintype.card I) (∑ i, x i) a c * f x a c) := by
  rw [E_draw]
  refine (η.samples I).E_congr fun x hx => ?_
  rw [← E_push _ (fun y : I → G => (y j,y k)) (fun y => f x y.1 y.2),E,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [b_given_sum η h hx a c]

theorem E_left (f : (I → G) → ℝ) :
    (draw η I).E (fun t => f t.1) = (η.samples I).E f := by
  rw [← E_push _ Prod.fst f,(coupling η I).left]

theorem E_right (f : (I → G) → ℝ) :
    (draw η I).E (fun t => f t.2) = (η.samples I).E f := by
  rw [← E_push _ Prod.snd f,(coupling η I).right]

theorem posterior_unique {Ω A B : Type} [Fintype Ω] [Fintype A]
    (μ : Law Ω) (S : Ω → B) (Z : Ω → A) (g : Ω → A → ℝ)
    (hg : ∀ x y, S x = S y → g x = g y)
    (h : ∀ f : B → A → ℝ, μ.E (fun t => f (S t) (Z t)) =
      μ.E (fun t => ∑ a, g t a * f (S t) a))
    {x : Ω} (hx : 0 < μ x) (a : A) :
    (posterior μ S x).push Z a = g x a := by
  rw [push_apply,posterior,E_condition _ _ (fiber_pos μ S hx),
      div_eq_iff (fiber_pos μ S hx).ne',prob_E,← E_mul_left]
  rw [h (fun s z => if s = S x then (if z = a then 1 else 0) else 0)]
  refine μ.E_congr fun y _ => ?_
  by_cases hy : S y = S x
  · simp only [hg y x hy,hy,ite_true,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ]
  simp [hy]

theorem p_given_obs {B : Type} (S : (I → G) → B) (hS : ∀ x y, S x = S y →
    ∑ i, x i = ∑ i, y i) (j : I)
    {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (fun u => S u.1) t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a := by
  refine posterior_unique _ _ _ (fun u => p η (Fintype.card I) (∑ i, u.1 i))
    (fun x y h => by rw [hS x.1 y.1 h]) ?_ ht a
  intro f
  rw [E_p η j (fun x => f (S x)),← E_left η]

theorem p_given_total (j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (fun u => ∑ i, u.1 i) t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a :=
  p_given_obs η (fun x => ∑ i, x i) (fun _ _ h => h) j ht a

theorem p_given_left (j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) Prod.fst t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a :=
  p_given_obs η id (fun x y h => by change x = y at h; rw [h]) j ht a

theorem p_given_view (j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (view Prod.fst univ) t).push (fun u => u.2 j) a =
      p η (Fintype.card I) (∑ i, t.1 i) a :=
  p_given_obs η (view id univ)
    (fun _ _ h => sum_congr rfl fun i hi => congrFun h ⟨i,hi⟩) j ht a

omit [Fintype G] in
theorem sum_update (x : I → G) (i : I) (z : G) :
    ∑ j, Function.update x i z j = ((∑ j, x j) - x i) + z := by
  rw [← sum_erase_add _ _ (mem_univ i),Function.update_self,← sum_erase_eq_sub (mem_univ i)]
  exact congrArg (· + z) (sum_congr rfl fun j hj =>
    Function.update_of_ne (mem_erase.mp hj).1 _ _)

theorem E_F (i j : I) (f : ((univ.erase i) → G) → G → ℝ) :
    (draw η I).E (fun t => f (view Prod.fst (univ.erase i) t) (t.2 j)) =
    (η.samples I).E (fun x => ∑ a,
      F η (Fintype.card I) ((∑ k, x k) - x i) a * f (view id (univ.erase i) x) a) := by
  let V : (I → G) → _ := view id (univ.erase i)
  let g (x : I → G) := ∑ a, p η (Fintype.card I) (∑ k, x k) a * f (V x) a
  have hV (x : I → G) (z : G) : V (Function.update x i z) = V x :=
    funext fun j => Function.update_of_ne (mem_erase.mp j.property).1 _ _
  change (draw η I).E (fun t => f (V t.1) (t.2 j)) = _
  rw [E_p η j (fun x => f (V x)),← E_update η i g]
  refine (η.samples I).E_congr fun x _ => ?_
  simp only [g,sum_update,hV,E_sum,E_mul_right,F,V]

theorem F_given_erase (i j : I) {t : (I → G) × (I → G)} (ht : 0 < draw η I t) (a : G) :
    (posterior (draw η I) (view Prod.fst (univ.erase i)) t).push (fun u => u.2 j) a =
      F η (Fintype.card I) ((∑ k, t.1 k) - t.1 i) a := by
  refine posterior_unique (draw η I) (view Prod.fst (univ.erase i)) (fun u => u.2 j)
    (fun u => F η (Fintype.card I) ((∑ k, u.1 k) - u.1 i))
    ?_ ?_ ht a
  · intro x y h
    rw [← sum_erase_eq_sub (mem_univ i),← sum_erase_eq_sub (f := y.1) (mem_univ i)]
    exact congrArg (F η _) (sum_congr rfl fun k hk => congrFun h ⟨k,hk⟩)
  intro f
  rw [E_F η i j f,← E_left η]
  rfl

end LogRank.Heat.Rows
end

-- LogRank.Heat.RowsMass
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

theorem p_nn (n : ℕ) (q a : G) : 0 ≤ p η n q a :=
  div_nonneg (mul_nonneg (η.nn _) ((η.walk _).nn _)) ((η.walk _).nn _)

theorem b_nn (n : ℕ) (q a c : G) : 0 ≤ b η n q a c :=
  div_nonneg (mul_nonneg (mul_nonneg (η.nn _) (η.nn _))
      ((η.walk _).nn _)) ((η.walk _).nn _)

theorem F_nn (n : ℕ) (u a : G) : 0 ≤ F η n u a :=
  η.E_nonneg fun _ => p_nn η _ _ _

theorem gap_nn (n : ℕ) (q : G) : 0 ≤ gap η n q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem b_comm (n : ℕ) (q a c : G) : b η n q a c = b η n q c a := by
  rw [b,b,mul_comm (η a),sub_right_comm]

theorem p_total {n : ℕ} (hn : 1 ≤ n) {q : G} (hq : 0 < η.walk n q) :
    ∑ a, p η n q a = 1 := by
  have h : (η.conv (η.walk (n-1))) = η.walk n := by
    rw [← walk_succ,Nat.sub_add_cancel hn]
  simp only [p,← sum_div]
  change (η.E fun a => η.walk (n-1) (q-a)) / _ = _
  rw [← conv_apply,h,div_self hq.ne']

theorem p_le_one {n : ℕ} (hn : 1 ≤ n) (q a : G) : p η n q a ≤ 1 := by
  rcases ((η.walk n).nn q).eq_or_lt with h|h
  · rw [p,← h,div_zero]; exact zero_le_one
  rw [← p_total η hn h]
  exact single_le_sum (fun z _ => p_nn η n q z) (mem_univ a)

theorem F_le_one {n : ℕ} (hn : 1 ≤ n) (u a : G) : F η n u a ≤ 1 :=
  η.E_le_of_forall_le fun _ _ => p_le_one η hn _ _

theorem b_marginal {n : ℕ} (hn : 2 ≤ n) (q a : G) :
    ∑ c, b η n q a c = p η n q a := by
  have h : (η.conv (η.walk (n-2))) = η.walk (n-1) := by
    rw [← walk_succ,show n-2+1 = n-1 by omega]
  simp only [b,p,← sum_div,mul_assoc,← mul_sum]
  change (η a * η.E (fun c => η.walk (n-2) (q-a-c))) / _ = _
  rw [← conv_apply,h]

theorem b_total {n : ℕ} (hn : 2 ≤ n) {q : G} (hq : 0 < η.walk n q) :
    ∑ a, ∑ c, b η n q a c = 1 := by
  simp only [b_marginal η hn,p_total η (show 1 ≤ n by omega) hq]

theorem b_le_p {n : ℕ} (hn : 2 ≤ n) (q a c : G) : b η n q a c ≤ p η n q a := by
  rw [← b_marginal η hn]
  exact single_le_sum (fun z _ => b_nn η n q a z) (mem_univ c)

theorem b_ac {n : ℕ} (hn : 2 ≤ n) {q a c : G} (h : 0 < b η n q a c) :
    0 < p η n q a * p η n q c :=
  mul_pos (h.trans_le (b_le_p η hn _ _ _))
    (h.trans_le ((b_comm η n q a c).le.trans (b_le_p η hn _ _ _)))

end LogRank.Heat.Rows
end

-- LogRank.Heat.Pinsker
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

theorem hellinger_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x * (log x - log y) - x + y := by
  rcases hx.eq_or_lt with he|hx'
  · rw [← he]
    simp [sq_sqrt hy]
  have hy' := ha hx'
  have hs := sqrt_pos.mpr hx'
  have ht := sqrt_pos.mpr hy'
  have hi := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne',log_sqrt hy,log_sqrt hx] at hi
  have hm := mul_le_mul_of_nonneg_left hi hx
  rw [mul_sub x _ 1,mul_one,show x * (√y / √x) = √x * √y from by
    rw [← mul_div_assoc,div_eq_iff hs.ne']
    nlinarith [congrArg (· * √y) (sq_sqrt hx)]] at hm
  nlinarith [sq_sqrt hx,sq_sqrt hy]

theorem pinsker {A : Type} [Fintype A] (μ ν : A → ℝ) (hm : ∀ a, 0 ≤ μ a)
    (hn : ∀ a, 0 ≤ ν a) (hp : ∑ a, μ a = 1) (hq : ∑ a, ν a = 1)
    (ha : ∀ a, 0 < μ a → 0 < ν a) :
    (∑ a, |μ a - ν a|)^2 ≤ 4 * ∑ a, μ a * (log (μ a) - log (ν a)) := by
  let f a := (√(μ a) - √(ν a))^2
  let g a := (√(μ a) + √(ν a))^2
  have hf : ∑ a, f a ≤ ∑ a, μ a * (log (μ a) - log (ν a)) := by
    refine (sum_le_sum fun a _ => hellinger_le (hm a) (hn a) (ha a)).trans_eq ?_
    rw [sum_add_distrib,sum_sub_distrib,hp,hq,sub_add_cancel]
  have hg : ∑ a, g a ≤ 4 := by
    calc
      _ ≤ ∑ a, 2 * (μ a + ν a) := by
        refine sum_le_sum fun a _ => ?_
        unfold g
        nlinarith [sq_sqrt (hm a),sq_sqrt (hn a),sq_nonneg (√(μ a) - √(ν a))]
      _ = 4 := by rw [← mul_sum,sum_add_distrib,hp,hq]; norm_num
  have hs : (∑ a, |μ a - ν a|)^2 ≤ (∑ a, f a) * ∑ a, g a := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
      (fun _ _ => sq_nonneg _) (fun a _ => ?_)
    unfold f g
    rw [sq_abs,← mul_pow,mul_comm,← sq_sub_sq,sq_sqrt (hm a),sq_sqrt (hn a)]
  rw [mul_comm 4]
  exact hs.trans (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hf))

namespace Rows
variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

def pairInfo (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, b η n q a c * (log (b η n q a c) - log (p η n q a * p η n q c))

theorem gap_sq {n : ℕ} (hn : 2 ≤ n) {q : G} (hq : 0 < η.walk n q) :
    gap η n q ^ 2 ≤ 4 * pairInfo η n q := by
  let μ : G × G → ℝ := fun x => b η n q x.1 x.2
  let ν : G × G → ℝ := fun x => p η n q x.1 * p η n q x.2
  have hm : ∑ x, μ x = 1 := by rw [Fintype.sum_prod_type]; exact b_total η hn hq
  have hv : ∑ x, ν x = 1 := by
    simp only [Fintype.sum_prod_type,ν,← mul_sum,p_total η (show 1 ≤ n by omega) hq,mul_one]
  have hs := pinsker μ ν (fun _ => b_nn η _ _ _ _)
    (fun _ => mul_nonneg (p_nn η _ _ _) (p_nn η _ _ _)) hm hv (fun _ => b_ac η hn)
  simpa only [Fintype.sum_prod_type,μ,ν,pairInfo,gap] using hs

end Rows
end LogRank.Heat
end

-- LogRank.ScaleTransfer.Concentration
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V : Type} [Fintype X] [Fintype V] {μ ν ρ : Law X}
  {K a b r L : ℝ}

lemma Change.mono (h : Change μ ν a) (hab : a ≤ b) : Change μ ν b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hab) (μ.nn x))

lemma Change.trans (h : Change μ ν a) (g : Change ν ρ b) : Change μ ρ (a+b) := by
  intro x
  rw [add_comm, exp_add, mul_assoc]
  exact (g x).trans (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le)

lemma Change.ac (h : Change μ ν a) : ν.AC μ :=
  fun x hx => pos_of_mul_pos_right (hx.trans_le (h x)) (exp_pos _).le

lemma Change.prob (h : Change μ ν a) (A : X → Prop) :
    ν.prob A ≤ exp a * μ.prob A := by
  simp only [Law.prob, mul_sum, mul_ite, mul_zero]
  exact sum_le_sum fun i _ => by split <;> [exact h _; exact le_rfl]

lemma change_condition (A : X → Prop) (ha : 0 < μ.prob A) :
    Change μ (μ.condition A) (-log (μ.prob A)) := by
  intro x
  rw [Law.condition_apply _ _ ha, exp_neg, exp_log ha, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by split <;> [exact le_rfl; exact μ.nn _]) ha.le

lemma prob_union (μ : Law X) (A B : X → Prop) :
    μ.prob (fun x => A x ∨ B x) ≤ μ.prob A + μ.prob B := by
  simp only [Law.prob, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := μ.nn x
  split_ifs <;> first | linarith | tauto

lemma test_pin [DecidableEq V] {σ τ : State V} (ha : σ.AC τ)
    {F : Mat V} (hf : Small F) :
    ((F * σ.A).trace - (F * τ.A).trace)^2 ≤ 4 * σ.rel τ := by
  let h := σ.psd.isHermitian.sub τ.psd.isHermitian
  let e := frame h
  let p := (basisTest e).law σ
  let q := (basisTest e).law τ
  have hm : (∑ i, |p i - q i|)^2 ≤ 4 * σ.rel τ :=
    (Heat.pinsker p q p.nn q.nn p.total q.total ((basisTest e).law_ac ha)).trans
      (mul_le_mul_of_nonneg_left ((basisTest e).dpi ha) (by norm_num))
  have he : e.op h.eigenvalues = σ.A - τ.A := spectral _
  have hd : |(F * σ.A).trace - (F * τ.A).trace| ≤ ∑ i, |p i - q i| := by
    rw [← trace_sub, ← Matrix.mul_sub, ← he, e.trace_op]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hh : p i - q i = h.eigenvalues i := by
      rw [show p i = _ from measure_basis e σ i, show q i = _ from measure_basis e τ i,
        ← quad_sub]
      exact (congrArg (fun A => quad A (e.U.col i)) he.symm).trans (e.op_basis _ _)
    rw [hh, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((contract_quad hf _).trans_eq (e.col_unit i))
  exact (sq_le_sq.mpr (hd.trans (le_abs_self _))).trans hm

lemma event_control [DecidableEq V] (s : Signal μ V) (hk : 0 < K)
    (h : s.Balanced K) {A : X → Prop} (ha : 0 < μ.prob A)
    {F : Mat V} (hf : Small F) :
    K * ((μ.condition A).E (fun x => quad F (s.v x)) - μ.E (fun x => quad F (s.v x)))^2 ≤
      4 * (1 - log (μ.prob A)) := by
  have hs := test_pin (s.event_abs A) hf
  rw [← Ensemble.mean_test, ← Ensemble.mean_test] at hs
  refine (mul_le_mul_of_nonneg_left hs hk.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.balanced_rel hk.le h ha) (by norm_num)

lemma tails_of_control {f : X → ℝ}
    (h : ∀ A : X → Prop, 0 < μ.prob A →
      4 * K^a * ((μ.condition A).E f - μ.E f)^2 ≤ 1 - log (μ.prob A)) :
    Tails μ K a f := by
  intro t ht
  rcases le_total (K^a * t^2) (1/2) with hsmall | hbig
  · refine (μ.prob_le_one _).trans ?_
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _), ← le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    refine hsmall.trans ?_
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have hb {A : X → Prop} (ha : 0 < μ.prob A → t ≤ |(μ.condition A).E f - μ.E f|) :
      μ.prob A ≤ exp (-(K^a) * t^2) := by
    rcases (μ.prob_nn A).eq_or_lt with h₀|h₀
    · exact h₀.ge.trans (exp_pos _).le
    have hk := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/2).trans_le hbig) (sq_nonneg _)
    have hs : t^2 ≤ ((μ.condition A).E f - μ.E f)^2 :=
      sq_le_sq.mpr (by rw [abs_of_pos ht]; exact ha h₀)
    rw [← log_le_iff_le_exp h₀]
    linarith [mul_le_mul_of_nonneg_left hs hk.le, h A h₀]
  let A := fun x => t < f x - μ.E f
  let B := fun x => t < -(f x - μ.E f)
  have h₁ : μ.prob A ≤ exp (-(K^a) * t^2) := hb fun hp => by
    have he : t + μ.E f ≤ (μ.condition A).E f :=
      Law.le_E_of_forall_le _ fun x hx =>
        (le_sub_iff_add_le.mp (((μ.condition_pos_iff _ hp x).mp hx).2 : t < _).le)
    exact (le_sub_iff_add_le.mpr he).trans (le_abs_self _)
  have h₂ : μ.prob B ≤ exp (-(K^a) * t^2) := hb fun hp => by
    have he : (μ.condition B).E f ≤ μ.E f - t := by
      refine Law.E_le_of_forall_le _ fun x hx => ?_
      have hx' : t < -(f x - μ.E f) := ((μ.condition_pos_iff _ hp x).mp hx).2
      linarith
    exact le_trans (by linarith) (neg_le_abs _)
  rw [two_mul]
  refine (μ.prob_mono (P := fun x => t < |f x - μ.E f|) (Q := fun x => A x ∨ B x)
    (fun x hx => ?_)).trans ((prob_union _ _ _).trans (add_le_add h₁ h₂))
  exact (lt_abs.mp hx).imp_right (fun hy => by unfold B; linarith)

lemma select_tests (s : Signal μ V) (hK : 0 < K) (hL : 0 < L) :
    ∃ ν : Law X, Change μ ν (16 * K^a * L^2 * log (Fintype.card V : ℝ)) ∧
      ∀ F : Mat V, Small F → Tails ν K a (fun x => L * quad F (s.v x)) := by
  let T := 16 * K^a * L^2
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨A,hA,hcost,hs⟩ := s.select ht.le
  refine ⟨μ.condition A, (change_condition _ hA).mono hcost, fun F hF => ?_⟩
  apply tails_of_control
  intro B hB
  have hu := event_control _ ht hs hB hF
  rw [Law.E_mul_left, Law.E_mul_left, ← mul_sub, mul_pow]
  change T * (((μ.condition A).condition B).E (fun x => quad F (s.v x)) -
    (μ.condition A).E (fun x => quad F (s.v x)))^2 ≤ _ at hu
  unfold T at hu
  linarith only [hu]

end LogRank.ScaleTransfer
end

-- LogRank.ScaleBalance.Trim
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Entropy.Law ScaleTransfer
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable {Θ : Mat V}

lemma Variation.likelihood (h : Variation p₀ p K s q t) (hp : p.AC p₀)
    (hk : 0 ≤ K) : Change p₀ p (p.KL p₀ + K/2) := by
  intro x
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx]
    exact mul_nonneg (exp_pos _).le (p₀.nn _)
  have h₀ := hp x hx
  rw [← log_le_log_iff hx (mul_pos (exp_pos _) h₀),log_mul (exp_pos _).ne' h₀.ne',log_exp]
  linarith only [h.score x hx,mul_nonneg hk (sq_nonneg (vnorm (s x)))]

lemma bounded_mass (hs : hs2 (sample p s) = 1) :
    1/2 ≤ p.prob (fun x => vnorm (s x) ≤ 2) := by
  rw [sample_sq] at hs
  have h : p.E (fun x => 1 - vnorm (s x)^2 / 2) ≤
      p.prob (fun x => vnorm (s x) ≤ 2) := by
    rw [prob_E]
    apply E_mono
    intro x _
    split
    · nlinarith [sq_nonneg (vnorm (s x))]
    · nlinarith
  rw [E_sub,E_const,show p.E (fun x => vnorm (s x)^2 / 2) =
    2⁻¹ * p.E (fun x => vnorm (s x)^2) by
      simp only [div_eq_inv_mul,E_mul_left],hs] at h
  linarith

structure Matched (μ : Law X) (s : X → V → ℝ) (Θ : Mat V) (b : ℝ) : Prop where
  bound : ∀ x, 0 < μ x → vnorm (s x) ≤ 2
  close : ∀ ρ : Law X, Change μ ρ b → nuclear (second ρ s - Θ) ≤ 8/b

lemma Variation.stable (h : Variation p₀ p K s q t)
    (ht : hs2 (sample q t) = 1) (hb : 1 ≤ b) (hK : b^4 ≤ K)
    (hρ : Change p ρ (1+b)) :
    nuclear (second ρ s - second q t) ≤ 8/b := by
  have hb₀ : 0 < b := by linarith
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hh := h.deviation ρ hρ.ac
  have he : ρ.KL p ≤ 1 + b := by
    simpa only [log_exp] using KL_le_log (exp_pos _) hρ
  have hf : 2 * ρ.KL p ≤ K * (2/b)^2 := by
    calc
      _ ≤ 4*b^2 := by nlinarith
      _ = b^4 * (2/b)^2 := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hj := le_of_mul_le_mul_left (hh.trans hf) hk
  rw [← ht] at hj
  have hr := procrustes (sample ρ s) (sample q t) (by positivity) hj
  rw [sample_gram,sample_gram,fnorm,ht,sqrt_one] at hr
  exact hr.trans (by field_simp; linarith)

theorem Variation.trim (h : Variation p₀ p K s q t) (hp : p.AC p₀)
    (hs : hs2 (sample p s) = 1) (ht : hs2 (sample q t) = 1)
    (hb : 1 ≤ b) (hK : b^4 ≤ K) :
    ∃ μ : Law X, μ.AC p ∧ Change p₀ μ (p.KL p₀ + K/2 + 1) ∧
      Matched μ s (second q t) b := by
  let A := fun x => vnorm (s x) ≤ 2
  have ha : 1/2 ≤ p.prob A := bounded_mass hs
  have ha' : 0 < p.prob A := by linarith
  have hc : Change p (p.condition A) 1 := by
    apply (change_condition A ha').mono
    have he := log_le_log (by norm_num) ha
    rw [log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one] at he
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨_,hc.ac,(h.likelihood hp (le_trans (by positivity) hK)).trans hc,
    fun x hx => ((p.condition_pos_iff A ha' x).mp hx).2,
    fun ρ hρ => h.stable ht hb hK (hc.trans hρ)⟩

end LogRank.ScaleBalance
end

-- LogRank.ScaleBalance.Stable
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

def charge (K R : ℝ) := K * log R + K/2 + 1

theorem stable_factorization (hm : ∀ x y, (M x y)^2 = 1)
    (hr : (M.rank : ℝ) ≤ R) (p₀ : Law X) (q₀ : Law Y) (hb : 1 ≤ b) (hk : b^4 ≤ K) :
    ∃ (p : Law X) (q : Law Y) (V : Type) (_ : Fintype V)
        (s : X → V → ℝ) (t : Y → V → ℝ) (Θ : Mat V) (L : ℝ),
      Fintype.card V ≤ M.rank ∧ 1 ≤ L ∧ L^2 ≤ R ∧ Θ.PosSemidef ∧ Θ.trace = 1 ∧
      Represents M p q L s t ∧ Change p₀ p (charge K R) ∧ Change q₀ q (charge K R) ∧
      Matched p s Θ b ∧ Matched q t Θ b := by
  obtain ⟨p,q,h⟩ := exists_optimal hm K p₀ q₀
  obtain ⟨V,_,s,t,hd,hg,he,ht⟩ := factorization hm p q
  have hk' : 0 ≤ K := le_trans (by positivity) hk
  have hm' : ∀ y x, (Mᵀ y x)^2 = 1 := fun y x => hm x y
  have hs₁ : hs2 (sample p s) = 1 := by rwa [hs2_tr,sample_gram]
  have ht₁ : hs2 (sample q t) = 1 := by rwa [hs2_tr,sample_gram,← he]
  have hg' : Represents Mᵀ q p (cost Mᵀ q p) t s := by rw [cost_flip]; exact hg.flip
  have h₁ := h.variation hm hk' hg hs₁ ht₁
  have h₂ := h.flip.variation hm' hk' hg' ht₁ hs₁
  obtain ⟨μ,hμ,hμ',hu⟩ := h₁.trim h.row hs₁ ht₁ hb hk
  obtain ⟨ν,hν,hν',hv⟩ := h₂.trim h.col ht₁ hs₁ hb hk
  rw [← he] at hu
  have hcp := cost_bounds hm p q
  refine ⟨μ,ν,V,inferInstance,s,t,second p s,cost M p q,hd,hcp.1,hcp.2.trans hr,
    second_psd _ _,ht,hg.ac hμ hν,hμ'.mono ?_,hν'.mono ?_,hu,hv⟩
  · unfold charge
    linarith only [h.row_KL hm hk' hr]
  · unfold charge
    linarith only [h.flip.row_KL hm' hk' (show ((Mᵀ.rank : ℕ) : ℝ) ≤ R by
      rwa [rank_transpose])]

end LogRank.ScaleBalance
end

-- LogRank.ScaleBalance.Prediction
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer Entropy.Law
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable {Θ : Mat V} {u v : V → ℝ}

lemma outer_norm (u : V → ℝ) (v : W → ℝ) :
    fnorm (vecMulVec u v) = vnorm u * vnorm v := by
  rw [fnorm,vnorm,vnorm,← sqrt_mul (dot_nn _),dot_sq,dot_sq]
  simp only [hs2,vecMulVec_apply,mul_pow,← mul_sum,← sum_mul]

lemma outer_ip (p : Law X) (s : X → V → ℝ) (u v : V → ℝ) :
    ip (second p s) (vecMulVec u v) = p.E fun x => (s x ⬝ᵥ u) * (s x ⬝ᵥ v) := by
  rw [second,ip,transpose_sum,Finset.sum_mul,trace_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  change ip _ _ = _
  simp only [ip_sum,projector,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,dotProduct,
    sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Matched.test (h : Matched p s Θ b) (hr : Change p ρ b)
    (hu : vnorm u ≤ 2) (hv : vnorm v ≤ 2) :
    |ρ.E (fun x => (s x ⬝ᵥ u) * (s x ⬝ᵥ v)) - ip Θ (vecMulVec u v)| ≤ 32/b := by
  rw [← outer_ip,← ip_sub]
  apply (ip_bound _ _).trans
  rw [outer_norm]
  have he : fnorm (second ρ s - Θ) ≤ nuclear (second ρ s - Θ) :=
    sqrt_le_iff.mpr ⟨ScaleNuclear.nonneg _,(frob_bound _).1⟩
  calc
    _ ≤ 8/b * (2*2) := mul_le_mul (he.trans (h.close ρ hr))
      (mul_le_mul hu hv (vnorm_nn _) (by norm_num))
      (mul_nonneg (vnorm_nn _) (vnorm_nn _))
      ((ScaleNuclear.nonneg _).trans (h.close ρ hr))
    _ = _ := by ring

lemma Matched.forced (h : Matched p s Θ b) (hb : 0 < b)
    (hl : 64 * L^2 ≤ b) (hu : vnorm u ≤ 2) (hv : vnorm v ≤ 2)
    {A : X → Prop} {c : ℝ} (ha : exp (-b) ≤ p.prob A)
    (hc : ∀ x, 0 < p x → A x → L^2 * ((s x ⬝ᵥ u) * (s x ⬝ᵥ v)) = c) :
    |c - L^2 * ip Θ (vecMulVec u v)| ≤ 1/2 := by
  have hpos := (exp_pos _).trans_le ha
  have hr : Change p (p.condition A) b := (change_condition A hpos).mono (by
    have hh := log_le_log (exp_pos _) ha
    rw [log_exp] at hh
    linarith)
  have he : L^2 * (p.condition A).E (fun x => (s x ⬝ᵥ u) * (s x ⬝ᵥ v)) = c := by
    rw [← E_mul_left]
    exact ((p.condition A).E_congr fun x hx => by
      obtain ⟨hx',ha'⟩ := (p.condition_pos_iff A hpos x).mp hx
      exact hc x hx' ha').trans ((p.condition A).E_const c)
  have hg := mul_le_mul_of_nonneg_left (h.test hr hu hv) (sq_nonneg L)
  rw [← he,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact hg.trans (by field_simp; linarith)

theorem predict (h : Matched p s Θ b) (hb : 0 < b) (hl : 64 * L^2 ≤ b)
    (hm : ∀ x y, (M x y)^2 = 1) (hr : Represents M p q L s t)
    (ht : ∀ y, 0 < q y → vnorm (t y) ≤ 2)
    (z y : Y) (hz : 0 < q z) (hy : 0 < q y) :
    ∃ c : ℝ, p.prob (fun x => M x z * M x y ≠ c) ≤ exp (-b) := by
  let f := fun x => M x z * M x y
  have he (x) : f x = 1 ∨ f x = -1 :=
    sq_eq_one_iff.mp (by unfold f; rw [mul_pow,hm,hm,mul_one])
  have ht' (x) (hx : 0 < p x) :
      L^2 * ((s x ⬝ᵥ t z) * (s x ⬝ᵥ t y)) = f x := by
    dsimp only [f]
    rw [hr x z hx hz,hr x y hx hy]
    ring
  by_contra! hbad
  have h₁ := h.forced hb hl (ht z hz) (ht y hy) (hbad (-1)).le
    (c := 1) (fun x hx ha => (ht' x hx).trans ((he x).resolve_right ha))
  have h₂ := h.forced hb hl (ht z hz) (ht y hy) (hbad 1).le
    (c := -1) (fun x hx ha => (ht' x hx).trans ((he x).resolve_left ha))
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

end LogRank.ScaleBalance
end

-- LogRank.ScaleBalance.Events
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer Entropy.Law
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

lemma prob_neg (p : Law X) (A : X → Prop) :
    p.prob (fun x => ¬ A x) + p.prob A = 1 := by
  rw [prob,prob,← sum_add_distrib,← p.total]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : A x <;> simp [h]

omit [Fintype Y] in
lemma union_bound (p : Law X) (S : Finset Y) (A : Y → X → Prop)
    (h : ∀ y ∈ S, p.prob (A y) ≤ b) :
    p.prob (fun x => ∃ y ∈ S, A y x) ≤ S.card * b := by
  induction S using Finset.induction_on with
  | empty => simp [prob]
  | @insert y S hy ih =>
    have he : (fun x => ∃ z ∈ insert y S, A z x) =
        fun x => A y x ∨ ∃ z ∈ S, A z x := by ext; simp
    rw [he,card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (prob_union _ _ _).trans (add_le_add (h _ (mem_insert_self _ _))
      (ih fun z hz => h _ (mem_insert_of_mem hz)))

omit [Fintype Y] in
lemma simultaneous (p : Law X) (S : Finset Y) (A : Y → X → Prop)
    (h : ∀ y ∈ S, p.prob (fun x => ¬ A y x) ≤ b) (hc : S.card * b ≤ 1/2) :
    1/2 ≤ p.prob (fun x => ∀ y ∈ S, A y x) := by
  have hh := prob_neg p (fun x => ∀ y ∈ S, A y x)
  have he : (fun x => ¬ ∀ y ∈ S, A y x) = (fun x => ∃ y ∈ S, ¬ A y x) := by
    ext
    simp only [not_forall,exists_prop]
  rw [he] at hh
  linarith only [hh,(union_bound p S (fun y x => ¬ A y x) h).trans hc]

lemma majority (p : Law X) (A : X → Prop) (f : X → ℝ) (hf : ∀ x, (f x)^2 = 1) :
    ∃ a : ℝ, p.prob A / 2 ≤ p.prob (fun x => A x ∧ 0 < p x ∧ f x = a) := by
  let E := fun a x => A x ∧ 0 < p x ∧ f x = a
  have h : p.prob A ≤ p.prob (E 1) + p.prob (E (-1)) := by
    rw [prob,prob,prob,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rcases (p.nn x).eq_or_lt with hx|hx
    · simp [← hx]
    rcases sq_eq_one_iff.mp (hf x) with he|he <;> norm_num [E,hx,he]
  by_contra! he
  exact absurd h (by linarith only [he 1,he (-1)])

lemma prob_true (p : Law X) : p.prob (fun _ => True) = 1 := by
  simp only [prob,ite_true,p.total]

lemma witness (p : Law X) (A : X → Prop) (h : 0 < p.prob A) : ∃ x, A x := by
  by_contra! hn
  simp [prob,hn] at h

lemma lift_mass (h : Change p₀ p b) {A : X → Prop} (ha : 1/4 ≤ p.prob A) :
    exp (-(b+4)) ≤ p₀.prob A := by
  have he : exp (-4) ≤ 1/4 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 4]
  have hh := he.trans (ha.trans (h.prob A))
  rw [show -(b+4) = -4-b by ring,exp_sub,div_le_iff₀ (exp_pos _),mul_comm]
  exact hh

end LogRank.ScaleBalance
end

-- LogRank.ScaleCuts.Fixed
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {μ : Law X} {w : X → U → ℝ}

lemma prob_mono_on {P Q : X → Prop} (h : ∀ x, 0 < μ x → P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  rw [Law.prob_E,Law.prob_E]
  apply μ.E_mono
  intro x hx
  by_cases hp : P x
  · simp [hp,h x hx hp]
  simp [hp]
  split <;> norm_num

lemma test (hA : Bound A R) (hr : 0 < R) (hv : vnorm v ≤ 1)
    (hw : Scalar μ K a w) (hm : (μ.E fun x => pulse A (w x) v ^ 2) ≤ 1) :
    μ.prob (fun x => 4 < pulse A (w x) v) ≤
      2 * exp (-(K^a) * (1/R^2)^2) := by
  let T := right A v
  let P := (1/R^2) • (Tᵀ * T)
  have ht : Op T R := right_op hA hr.le hv
  have hp : Small P := by
    have h := (ht.transpose.comp ht).scale (by positivity : 0 ≤ 1/R^2)
    rw [← sq,one_div,inv_mul_cancel₀ (by positivity)] at h
    simpa only [P,one_div] using h.small
  have he (x) : quad P (w x) = 1/R^2 * pulse A (w x) v ^ 2 := by
    dsimp only [P,T]
    rw [quad_smul,quad_gram,right_mul,pulse,vnorm_sq]
  have hh := hw P hp (1/R^2) (by positivity)
  simp only [he,Law.E_mul_left] at hh
  apply le_trans _ hh
  refine μ.prob_mono fun x hx => ?_
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [← mul_sub]
  exact lt_mul_of_one_lt_right (by positivity) (by nlinarith)

lemma real_of_complex {P : Finset (V → ℝ)}
    (h : ∀ u : U → ℂ, cnorm u ≤ 1 →
      (∀ v ∈ P, cnorm ((A.map Complex.ofReal) *ᵥ
        productPair u (fun j => (v j : ℂ))) ≤ 4) →
      ∀ v : V → ℂ, cnorm ((A.map Complex.ofReal) *ᵥ productPair u v) ≤ M * cnorm v)
    (hu : vnorm u ≤ 1) (hp : ∀ y ∈ P, pulse A u y ≤ 4) (v : V → ℝ) :
    pulse A u v ≤ M * vnorm v := by
  have he (v : V → ℝ) : cnorm ((A.map Complex.ofReal) *ᵥ productPair (lift u) (lift v)) =
      pulse A u v := by
    have hh : productPair (lift u) (lift v) = lift (prodVec u v) := by
      funext i; simp [productPair,prodVec,lift]
    rw [hh,mul_lift,cnorm_lift,pulse]
  rw [← he,← cnorm_lift v]
  exact h _ (by rwa [cnorm_lift]) (fun y hy => (he y).trans_le (hp y hy)) _

lemma finite_tests (h : Cover C L) (hk : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) {a' : ℝ} (ha : 0 < a') (ha' : a' ≤ 1)
    (hL : (2+D+1/a'+log (2*R))^L ≤ log K)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hA : Bound A R)
    (hu' : ∀ x, 0 < μ x → vnorm (w x) ≤ 1) (hw : Scalar μ K a w)
    (hm : ∀ v, (μ.E fun x => pulse A (w x) v ^ 2) ≤ vnorm v ^ 2) :
    μ.prob (fun x => ∃ v, multiplier C D a' * vnorm v < pulse A (w x) v) ≤
      exp (K^a') * (2 * exp (-(K^a) * (1/R^2)^2)) := by
  obtain ⟨P,hP,hvP,ht⟩ := h hk hD hR ha ha' hL hu hv hz A hA
  have he (v) (hv : v ∈ P) := test hA (by linarith) (hvP v hv) hw
    ((hm v).trans (by simpa only [one_pow] using pow_le_pow_left₀ (vnorm_nn _) (hvP v hv) 2))
  have hh := ScaleBalance.union_bound μ P (fun v x => 4 < pulse A (w x) v) he
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_right hP (by positivity)))
  apply prob_mono_on
  rintro x hx ⟨v,hv⟩
  by_contra! hn
  exact hv.not_ge (real_of_complex ht (hu' x hx) hn v)

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Union
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {B : ℝ}

lemma Room.fourth (h : Room K a B) (hR : 0 < R) (hr : log R ≤ B) :
    R^4 ≤ K^(a/4) := by
  have hk : 0 < K := by linarith [h.two]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hk]
  push_cast
  linarith only [h.exponent,h.four,hr]

lemma Room.pencil_union (h : Room K a B) (hR : 0 < R) (hr : log R ≤ B) :
    exp (K^(a/4)) * (2 * exp (-(K^a) * (1/R^2)^2)) ≤ exp (-(K^(a/2))) := by
  have hk : 0 < K := by linarith [h.two]
  let y := K^(a/4)
  have hy : 4 ≤ y := by
    dsimp only [y]
    linarith only [h.four,h.ge (show a/64 ≤ a/4 by linarith [h.pos])]
  have hy' : 0 < y := by linarith
  have h₁ : K^a = y^4 := by
    unfold y
    rw [← rpow_mul_natCast hk.le]
    push_cast
    ring_nf
  have h₂ : K^(a/2) = y^2 := by
    unfold y
    rw [← rpow_mul_natCast hk.le]
    push_cast
    ring_nf
  have h₃ : y^3 ≤ K^a * (1/R^2)^2 := by
    rw [h₁,div_pow,one_pow,← pow_mul,show 2*2 = (4:ℕ) from rfl,
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),pow_succ y 3]
    exact mul_le_mul_of_nonneg_left (h.fourth hR hr) (by positivity)
  rw [h₂,← log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
  have h₄ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change y + (log 2 + -(K^a)*(1/R^2)^2) ≤ -(y^2)
  nlinarith only [h₃,h₄,hy,mul_le_mul_of_nonneg_right hy (sq_nonneg y)]

lemma room_of_pencil (hk : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hl : 16 ≤ L)
    (hL : (2+D+1/a+log (2*R))^L ≤ log K) :
    Room K a (2+D+1/a+log (2*R)) := by
  have ht := log_nonneg (by linarith : 1 ≤ 2*R)
  have hu := (one_le_div ha).mpr ha'
  exact ⟨hk,ha,by linarith,by linarith,(pow_le_pow_right₀ (by linarith) hl).trans hL⟩

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Operator
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

theorem operator_of_cover (h : Cover C L) {C' : ℝ} {L' : ℕ}
    (hc : 4*C ≤ C') (hl : 2*L ≤ L') (hn : 16 ≤ L') : Operator C' L' := by
  intro X U V Z _ _ _ _ K D R a ε hk hD hR ha ha' hε hε' hL hu hv hz μ w A hA hu' hw
  rw [show 2*R/ε = 2*(R/ε) by ring] at hL
  have h₀ : 4 ≤ R/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hp : 0 < R/ε := by linarith
  have ht := room_of_pencil hk hD h₀ ha ha' hn hL
  let B := 2+D+1/a+log (2*(R/ε))
  have hb : 4 ≤ B := ht.four
  have hlg : log (R/ε) ≤ log (2*(R/ε)) := log_le_log hp (by linarith)
  have hlg' := log_nonneg (by linarith : 1 ≤ R/ε)
  have hr : log (R/ε) ≤ B := by unfold B; linarith [ht.inv,one_div_pos.mpr ha]
  have hL' : (2+D+1/(a/4)+log (2*(R/ε)))^L ≤ log K := by
    have he : 1/(a/4) = 4*(1/a) := by ring
    apply le_trans _ hL
    calc
      _ ≤ (B^2)^L := by
        apply pow_le_pow_left₀ (by rw [he]; linarith [one_div_pos.mpr ha])
        rw [he]
        have h₁ : 1/a ≤ B := ht.inv
        have h₂ : 2+D+1/a+log (2*(R/ε)) = B := rfl
        nlinarith only [h₁,h₂,hb]
      _ ≤ B^L' := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hl
  obtain ⟨P,H,hP,h₁,h₂,h₃⟩ := precondition hA (by linarith) hε μ w
  have he := finite_tests h hk hD h₀ (by positivity : 0 < a/4) (by linarith)
    hL' hu hv hz hP hu' hw h₁
  apply le_trans _ (he.trans (ht.pencil_union hp hr))
  apply μ.prob_mono
  rintro x ⟨v,hv⟩
  refine ⟨H *ᵥ v,?_⟩
  rw [h₂]
  have hM : multiplier C D (a/4) ≤ multiplier C' D a := by
    rw [show multiplier C D (a/4) = multiplier (4*C) D a by unfold multiplier; ring_nf]
    exact multiplier_mono hc hD ha
  apply lt_of_mul_self_lt_mul_self₀ (show 0 ≤ pulse A (w x) v from vnorm_nn _)
  rw [← sq,← sq,mul_pow,h₃]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold multiplier; positivity) hM 2)
    (by rw [← h₃]; exact sq_nonneg _)) hv

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Precision
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {B : ℝ} {q : ℕ}

def loss (q : ℕ) (M : ℝ) := 2*((q:ℝ)+1)*M^(q+1)

def liftDegree (C : ℝ) := ⌈C⌉₊ + 4

lemma loss_ge (q : ℕ) (h : 1 ≤ M) : 1 ≤ loss q M :=
  one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q]) (one_le_pow₀ h)

lemma lift_ge (h : 4 ≤ B) (C : ℝ) : C ≤ B^⌈C⌉₊ := by
  let m := ⌈C⌉₊
  have h' : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact (Nat.le_ceil C).trans (h'.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

lemma loss_log (C : ℝ) (hD : 1 ≤ D) (ha : 0 < a)
    (hb : 4 ≤ B) (hd : D+1 ≤ B) (hi : 1/a ≤ B) (hq : (q:ℝ)+1 ≤ B) :
    B + log (loss q (multiplier C D a)) ≤ B^(liftDegree C) := by
  let m := ⌈C⌉₊
  have hb₀ : 0 ≤ B := by linarith
  have hd' : 0 ≤ D+1 := by linarith
  have h₁ : ((q:ℝ)+1)*(C*(D+1)/a) ≤ B^m * B^3 := by
    calc
      _ = C * ((q+1:ℝ) * (D+1) * (1/a)) := by ring
      _ ≤ B^m * (B * B * B) := by
        have hc := lift_ge hb C
        gcongr
      _ = _ := by ring
  have h₂ : log (2*(q+1:ℝ)) ≤ 2*B := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 2*(q+1:ℝ)),hq]
  have h₃ : B ≤ B^m * B^3 :=
    (le_self_pow₀ (by linarith) (by decide : 3 ≠ (0:ℕ))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
  have h₄ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B^m * B^3)
  rw [loss,multiplier,log_mul (by positivity) (by positivity),log_pow,log_exp,Nat.cast_succ]
  change _ ≤ B^(m+4)
  rw [pow_add]
  linarith only [h₁,h₂,h₃,h₄]

lemma raise_precision (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 < a)
    (hb : 4 ≤ B) (hd : D+1 ≤ B) (hi : 1/a ≤ B) (hq : (q:ℝ)+1 ≤ B)
    (hR : 4 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 2+D+1/a+log (2*R/ε) ≤ B)
    {L' : ℕ} (hl : liftDegree C * L ≤ L') (hL : B^L' ≤ log K) :
    (2+D+1/a+log (2*R/(ε/loss q (multiplier C D a))))^L ≤ log K := by
  let F := loss q (multiplier C D a)
  have hf : 1 ≤ F := loss_ge _ (multiplier_ge hC hD ha)
  have hf' : 0 < F := by linarith
  have hr : 0 < R := by linarith
  have h₁ := loss_log C hD ha hb hd hi hq
  have h₂ : 0 ≤ log (2*R/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  rw [show 2*R/(ε/loss q (multiplier C D a)) = 2*R/ε * F from
    (by change 2*R/(ε/F) = _; field_simp),log_mul (by positivity) hf'.ne']
  refine le_trans (pow_le_pow_left₀ ?_ (show 2+D+1/a+(log (2*R/ε)+log F) ≤
    B^liftDegree C from ?_) L) ?_
  · linarith [one_div_pos.mpr ha,log_nonneg hf]
  · change B + log F ≤ _ at h₁
    linarith only [h₁,ht]
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by linarith) hl).trans hL

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Average
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {μ : Law X} {u₀ : X → U → ℝ} {v₀ : X → V → ℝ}

lemma average_exception (μ : Law X) (P : X → Prop) (f g : X → ℝ)
    (h : ∀ x, 0 < μ x → ¬P x → f x ≤ g x)
    (he : ∀ x, 0 < μ x → f x ≤ g x + b) :
    μ.E f ≤ μ.E g + b * μ.prob P := by
  rw [Law.prob_E,← Law.E_mul_left,← Law.E_add]
  apply Law.E_mono
  intro x hx
  split
  · rw [mul_one]
    exact he x hx
  · rw [mul_zero,add_zero]
    exact h x hx ‹_›

lemma pulse_bound (hA : Bound A R) (hr : 0 ≤ R) (hu : vnorm u ≤ 1) (hv : vnorm v ≤ 1) :
    pulse A u v ≤ R := by
  apply (hA _).trans
  rw [vnorm_prod]
  exact mul_le_of_le_one_right hr ((mul_le_of_le_one_right (vnorm_nn _) hv).trans hu)

lemma weighted_average (hR : 0 ≤ R) (hA : Bound A R)
    (h : ∀ x, 0 < μ x → vnorm (u₀ x) ≤ 1 ∧ vnorm (v₀ x) ≤ 1)
    (he : μ.prob (fun x => ∃ v, M^2 *
      (μ.E (fun y => (pulse A (u₀ y) v)^2) + ε^2 * (v ⬝ᵥ v))
      < (pulse A (u₀ x) v)^2) ≤ b) :
    μ.E (fun x => (pulse A (u₀ x) (v₀ x))^2) ≤
      M^2 * μ.E (fun x => μ.E fun y => (pulse A (u₀ y) (v₀ x))^2) +
        (M*ε)^2 + R^2 * b := by
  rw [← Law.E_mul_left]
  conv_rhs => lhs; rhs; rw [← μ.E_const ((M*ε)^2)]
  rw [← Law.E_add]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  refine average_exception _ _ _ _ ?_ ?_
  · intro x hx hg
    have h' := le_of_not_gt fun h' => hg ⟨v₀ x,h'⟩
    apply h'.trans
    rw [mul_add,mul_pow,← mul_assoc]
    apply add_le_add le_rfl
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [one_pow] using (vnorm_iff zero_le_one).mp (h x hx).2)
  · intro x hx
    apply le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (sq_nonneg _)
      (μ.E_nonneg fun _ => sq_nonneg _)) (sq_nonneg _))
    exact pow_le_pow_left₀ (vnorm_nn _) (pulse_bound hA hR (h x hx).1 (h x hx).2) _

lemma Room.exception {B : ℝ} (h : Room K a B) (hR : 0 < R) (hε : 0 < ε)
    (hb : log (2*R/ε) ≤ B) :
    R^2 * exp (-(K^(a/2))) ≤ (ε/2)^2 := by
  have he := h.ge (show a/64 ≤ a/2 by linarith [h.pos])
  have hd : 2*log (2*R/ε) ≤ K^(a/2) := by linarith [h.four]
  rw [log_div (by positivity) hε.ne',log_mul (by norm_num) hR.ne'] at hd
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_div hε.ne' (by norm_num)]
  push_cast
  linarith only [hd]

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Relative
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

theorem relative_of_operator (h : Operator C L) (hC : 0 ≤ C)
    {C' : ℝ} {L' : ℕ} (hc : C ≤ C') (hl : liftDegree C * L ≤ L') (hn : 16 ≤ L') :
    Relative C' L' := by
  intro X U V Z _ _ _ _ K D R a ε hk hD hR ha ha' hε hε' hL hu hv hz μ u v A hA hw hs
  let B := 2+D+1/a+log (2*R/ε)
  let M := multiplier C D a
  let δ := ε / loss 0 M
  have hm : 1 ≤ M := multiplier_ge hC hD ha
  have hf := loss_ge 0 hm
  have hd : 0 < δ := div_pos hε (by linarith)
  have hd' : δ ≤ 1 := (div_le_one (by linarith : 0 < loss 0 M)).mpr (hε'.trans hf)
  have ht : 0 ≤ log (2*R/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hi := (one_le_div ha).mpr ha'
  have hb : 4 ≤ B := by unfold B; linarith
  have hr : Room K a B := ⟨hk,ha,hb,by unfold B; linarith,
    (pow_le_pow_right₀ (by linarith) hn).trans hL⟩
  have hL' := raise_precision (q := 0) hC hD ha hb (by unfold B; linarith)
    hr.inv (by norm_num; linarith) hR hε hε' le_rfl hl hL
  have he := h hk hD hR ha ha' hd hd' hL' hu hv hz μ u A hA
    (fun x hx => (hw x hx).1) hs
  have hh := weighted_average (by linarith : 0 ≤ R) hA hw he
  have hsmall : M*δ = ε/2 := by
    have hm' : 0 < M := by linarith
    simp only [δ,loss,Nat.cast_zero,zero_add,pow_one]
    field_simp
  have hx := hr.exception (by linarith : 0 < R) hε (by unfold B; linarith)
  apply hh.trans
  change M^2 * _ + (M * δ)^2 + _ ≤ _
  rw [hsmall,add_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (μ.E_nonneg fun _ => μ.E_nonneg fun _ => sq_nonneg _)
    exact pow_le_pow_left₀ (by linarith) (multiplier_mono hc hD ha) _
  nlinarith only [hx,sq_nonneg ε]

end LogRank.ScaleCuts
end

-- LogRank.ScaleModel.Spectrum
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {X V W I : Type} [Fintype X] [Fintype V] [Fintype W] [Fintype I]
  {μ : Law X} {f : X → V → ℝ} {a b : ℝ}

def Spread (μ : Law X) (f : X → V → ℝ) (a : ℝ) : Prop :=
  ∀ v, μ.E (fun x => (f x ⬝ᵥ v)^2) ≤ a * (v ⬝ᵥ v)

lemma spread_iff : Spread μ f a ↔ Dom (second μ f) (a • (1 : Mat V)) := by
  simp only [Spread, Dom, quad_second, quad_smul, quad_one, dotProduct_comm]

lemma Spread.quad (h : Spread μ f a) (v : V → ℝ) :
    PowersEntropy.quad (second μ f) v ≤ a * (v ⬝ᵥ v) := by
  simpa only [quad_smul, quad_one] using spread_iff.mp h v

lemma Spread.mono (h : Spread μ f a) (g : a ≤ b) : Spread μ f b :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right g (dot_nn _))

lemma Spread.map (h : Spread μ f a) {A : Matrix W V ℝ} (ha : 0 ≤ a) (g : Op A b) :
    Spread μ (fun x => A *ᵥ f x) (a*b^2) := by
  intro v
  rw [mul_assoc]
  refine le_trans ?_ ((h (Aᵀ *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (g.transpose.quad v) ha))
  refine le_of_eq (μ.E_congr fun x hx => ?_)
  rw [mv_dot, transpose_transpose]

lemma Spread.smul (h : Spread μ f a) (b : ℝ) : Spread μ (b • f) (b^2*a) := by
  intro v
  simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_pow, Law.E_mul_left]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (sq_nonneg _)

lemma Bdd.spread (h : Bdd μ f a) : Spread μ f (a^2) := by
  intro v
  refine μ.E_le_of_forall_le fun x hx => (dot_cs _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((vnorm_iff ((vnorm_nn _).trans (h x hx))).mp (h x hx)) (dot_nn _)

lemma Spread.image (h : Spread μ f a) (A : Matrix W V ℝ) :
    μ.E (fun x => vnorm (A *ᵥ f x)^2) ≤ a * hs2 A := by
  simp only [vnorm_sq, ← quad_gram, trace_second, hs2_tr]
  have hc := (spread_iff.mp h).pair (gram_psd A)
  rwa [trace_mul_comm, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at hc

lemma Spread.rank_bound (h : Spread μ f a) {A : Matrix W V ℝ}
    (ha : 0 ≤ a) (g : Op A b) :
    μ.E (fun x => vnorm (A *ᵥ f x)^2) ≤ a * (Fintype.card W * b^2) :=
  (h.image A).trans (mul_le_mul_of_nonneg_left g.hs_bound ha)

structure Spectrum (μ : Law X) (f : X → V → ℝ) where
  e : Frame V
  mass : V → ℝ
  nn : ∀ i, 0 ≤ mass i
  eq : e.op mass = second μ f

namespace Spectrum
variable (S : Spectrum μ f) (s : Finset V)

def make (μ : Law X) (f : X → V → ℝ) : Spectrum μ f :=
  let h := second_psd μ f
  ⟨frame h.isHermitian, _, spectral_nn h, spectral _⟩

def basis : Matrix V s ℝ := S.e.U * push ((↑) : s → V)

def proj : Mat V := S.basis s * (S.basis s)ᵀ

lemma orth : (S.basis s)ᵀ * S.basis s = 1 := by
  rw [basis, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.e.Uᵀ,
    S.e.left, Matrix.one_mul, push_gram Subtype.val_injective]

lemma basis_op : Op (S.basis s) 1 := by
  apply Op.of_small
  intro v
  rw [← quad_gram, S.orth, quad_one]

lemma proj_op : Op (S.proj s) 1 := (S.basis_op s).on_left (S.basis_op s).transpose

lemma proj_op_eq : S.proj s = S.e.op (fun i => if i ∈ s then 1 else 0) := by
  let T := push ((↑) : s → V)
  have he : T*Tᵀ = diagonal (fun i => if i ∈ s then (1:ℝ) else 0) := by
    ext i j
    by_cases hi : i ∈ s
    · let k : s := ⟨i,hi⟩
      rw [Matrix.mul_apply, sum_eq_single k]
      · simp [T,push,k,diagonal_apply,hi,eq_comm]
      · intro l _ hl
        have hn : (l:V) ≠ i := fun h => hl (Subtype.ext h)
        simp [T,push,hn]
      · simp
    · have hn : ∀ l : s, (l:V) ≠ i := fun l h => hi (h ▸ l.property)
      simp [T, Matrix.mul_apply, push, hn, diagonal_apply, hi]
  rw [proj, basis, Frame.op, ← he, transpose_mul]
  simp only [T, Matrix.mul_assoc]

lemma proj_univ : S.proj univ = 1 := by
  simp only [S.proj_op_eq, mem_univ, ite_true, S.e.op_one]

lemma proj_compl : S.proj sᶜ = 1 - S.proj s := by
  rw [S.proj_op_eq, S.proj_op_eq, ← S.e.op_one, S.e.op_sub]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

lemma proj_sum (g : V → I) :
    ∑ i, S.proj (univ.filter (fun v => g v = i)) = 1 := by
  simp only [proj_op_eq, mem_filter, mem_univ, true_and]
  conv_rhs => rw [← S.e.op_one]
  simp only [Frame.op, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 3
  ext i j
  by_cases he : i = j <;> simp [he]

lemma proj_apply (v : V → ℝ) :
    S.proj s *ᵥ v = S.basis s *ᵥ ((S.basis s)ᵀ *ᵥ v) := (mulVec_mulVec _ _ _).symm

lemma proj_symm : (S.proj s)ᵀ = S.proj s := by
  rw [proj, transpose_mul, transpose_transpose]

lemma proj_square : S.proj s * S.proj s = S.proj s := by
  rw [proj, Matrix.mul_assoc, ← Matrix.mul_assoc (S.basis s)ᵀ, S.orth, Matrix.one_mul]

lemma proj_cov :
    second μ (fun x => S.proj s *ᵥ f x) =
    S.e.op (fun i => if i ∈ s then S.mass i else 0) := by
  have h : second μ (fun x => S.proj s *ᵥ f x) =
      S.proj s * second μ f * (S.proj s)ᵀ := by
    simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      projector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rw [h, S.proj_symm, ← S.eq, S.proj_op_eq, S.e.op_mul, S.e.op_mul]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

lemma proj_spread (ha : 0 ≤ a) (h : ∀ i ∈ s, S.mass i ≤ a) :
    Spread μ (fun x => S.proj s *ᵥ f x) a := by
  rw [spread_iff, S.proj_cov, ← S.e.op_one, S.e.op_scale]
  refine S.e.op_dom fun i => ?_
  rw [mul_one]
  split
  · exact h i ‹_›
  · exact ha

lemma mass_sum : ∑ i, S.mass i = (second μ f).trace := by rw [← S.eq, S.e.op_trace]

lemma card_mul (h : ∀ i ∈ s, a ≤ S.mass i) :
    (s.card:ℝ) * a ≤ (second μ f).trace := by
  calc
    _ = ∑ _i ∈ s, a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, S.mass i := sum_le_sum h
    _ ≤ ∑ i, S.mass i := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => S.nn i)
    _ = _ := S.mass_sum

lemma card_le (hb : 0 < b) (h : ∀ i ∈ s, b⁻¹ ≤ S.mass i) (hf : Bdd μ f 1) :
    (Fintype.card s : ℝ) ≤ b := by
  rw [Fintype.card_coe]
  have ht := (S.card_mul s h).trans hf.trace_second
  rwa [← div_eq_mul_inv, div_le_iff₀ hb, one_pow, one_mul] at ht

lemma proj_energy :
    μ.E (fun x => vnorm (S.proj s *ᵥ f x)^2) = ∑ i ∈ s, S.mass i := by
  simp only [vnorm_sq, ← moment_trace, moment_self, S.proj_cov, S.e.op_trace]
  rw [← sum_filter]
  simp

lemma high_error {Δ : Mat V} (hd : Δ.PosSemidef)
    (ht : Dom (second μ f) (a • (1 : Mat V) + Δ))
    (h : ∀ i ∈ s, 2*a ≤ S.mass i) :
    μ.E (fun x => vnorm (S.proj s *ᵥ f x)^2) ≤ 2*Δ.trace := by
  let q := fun i => quad Δ (S.e.U.col i)
  have hq : ∑ i, q i = Δ.trace := by
    simpa only [Frame.op_one, Matrix.mul_one, one_mul, q]
      using (S.e.trace_op Δ (fun _ => 1)).symm
  rw [proj_energy, ← hq, Finset.mul_sum]
  refine le_trans (b := ∑ i ∈ s, 2 * q i) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ =>
      mul_nonneg (by norm_num) (quad_nonneg hd _)))
  refine sum_le_sum fun i hi => ?_
  have hh := ht (S.e.U.col i)
  rw [← S.eq, S.e.op_basis, quad_plus, quad_smul, quad_one, S.e.col_unit, mul_one] at hh
  unfold q
  linarith only [hh,h i hi]

end Spectrum

lemma spectral_split (μ : Law X) (f : X → V → ℝ) (hf : Bdd μ f 1)
    (hb : 0 < b) :
    ∃ (I : Type) (_ : Fintype I) (A : Matrix V I ℝ),
      (Fintype.card I : ℝ) ≤ b ∧ Op A 1 ∧ Op (1 - A * Aᵀ) 1 ∧
      Spread μ (fun x => (1 - A * Aᵀ) *ᵥ f x) b⁻¹ := by
  let S := Spectrum.make μ f
  let s := univ.filter fun i => b⁻¹ < S.mass i
  refine ⟨s, inferInstance, S.basis s, S.card_le s hb ?_ hf, S.basis_op s, ?_⟩
  · intro i hi
    exact (mem_filter.mp hi).2.le
  · rw [← Spectrum.proj, ← S.proj_compl]
    refine ⟨S.proj_op _, S.proj_spread _ (by positivity) ?_⟩
    exact fun i hi => le_of_not_gt (fun h => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ _, h⟩))

lemma spectral_trim (μ : Law X) (f : X → V → ℝ) {Δ : Mat V} (hd : Δ.PosSemidef)
    (ha : 0 ≤ a) (ht : Dom (second μ f) (a • (1 : Mat V) + Δ)) :
    ∃ P : Mat V, Op P 1 ∧ Spread μ (fun x => P *ᵥ f x) (2*a) ∧
      μ.E (fun x => vnorm (f x - P *ᵥ f x)^2) ≤ 2*Δ.trace := by
  let S := Spectrum.make μ f
  let s := univ.filter fun i => 2*a < S.mass i
  refine ⟨S.proj sᶜ, S.proj_op _, S.proj_spread _ (by positivity) ?_, ?_⟩
  · exact fun i hi => le_of_not_gt (fun h => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ _, h⟩))
  · simp only [S.proj_compl, sub_mulVec, one_mulVec, sub_sub_cancel]
    exact S.high_error _ hd ht fun i hi => (mem_filter.mp hi).2.le

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Tensor
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {U V W : I → Type}
  [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

def tensorMap (A : ∀ i, Matrix (V i) (U i) ℝ) : Matrix (∀ i, V i) (∀ i, U i) ℝ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma product_dot (v w : ∀ i, U i → ℝ) :
    product v ⬝ᵥ product w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, product]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

lemma product_norm (v : ∀ i, U i → ℝ) :
    vnorm (product v) = ∏ i, vnorm (v i) := by
  rw [vnorm, product_dot, Real.sqrt_prod _ (fun _ _ => dot_nn _)]
  rfl

lemma product_le {a : I → ℝ} {v : ∀ i, U i → ℝ} (h : ∀ i, vnorm (v i) ≤ a i) :
    vnorm (product v) ≤ ∏ i, a i := by
  rw [product_norm]
  exact prod_le_prod₀ (fun _ _ => vnorm_nn _) (fun i _ => h i)

lemma product_unit {v : ∀ i, U i → ℝ} (h : ∀ i, vnorm (v i) ≤ 1) :
    vnorm (product v) ≤ 1 := by
  simpa only [prod_const_one] using product_le (a := fun _ => 1) h

omit [∀ i, Fintype (V i)] in
lemma tensorMap_apply (A : ∀ i, Matrix (V i) (U i) ℝ) (v : ∀ i, U i → ℝ) :
    tensorMap A *ᵥ product v = product (fun i => A i *ᵥ v i) := by
  funext x
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, tensorMap, of_apply, product]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

omit [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
lemma tensorMap_mul (A : ∀ i, Matrix (V i) (U i) ℝ) (B : ∀ i, Matrix (U i) (W i) ℝ) :
    tensorMap A * tensorMap B = tensorMap (fun i => A i * B i) := by
  ext x y
  simp only [tensorMap, Matrix.mul_apply, of_apply]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

omit [∀ i, Fintype (V i)] [∀ i, Fintype (U i)] [DecidableEq I] in
lemma tensorMap_transpose (A : ∀ i, Matrix (V i) (U i) ℝ) :
    (tensorMap A)ᵀ = tensorMap (fun i => (A i)ᵀ) := rfl

omit [∀ i, Fintype (V i)] [∀ i, Fintype (U i)] [DecidableEq I] in
lemma tensorMap_smul (a : I → ℝ) (A : ∀ i, Matrix (V i) (U i) ℝ) :
    tensorMap (fun i => a i • A i) = (∏ i, a i) • tensorMap A := by
  ext x y
  simp only [tensorMap, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

omit [∀ i, Fintype (U i)] [DecidableEq I] in
lemma tensorMap_one (U : I → Type) [∀ i, DecidableEq (U i)] :
    tensorMap (fun i => (1 : Mat (U i))) = 1 := by
  ext x y
  simp only [tensorMap, of_apply, Matrix.one_apply, prod_boole, mem_univ, forall_true_left,
    funext_iff]

lemma tensorMap_psd {A : ∀ i, Mat (U i)} (h : ∀ i, (A i).PosSemidef) :
    (tensorMap A).PosSemidef := by
  have ht := gram_psd (tensorMap fun i => root (h i))
  simpa only [tensorMap_transpose, tensorMap_mul, root_gram] using ht

omit [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] in
lemma tensorMap_add (A B : ∀ i, Matrix (V i) (U i) ℝ) :
    tensorMap (fun i => A i + B i) =
      ∑ s ∈ (univ : Finset I).powerset, tensorMap (fun i => if i ∈ s then A i else B i) := by
  ext x y
  simp only [tensorMap, of_apply, Matrix.sum_apply, Matrix.add_apply]
  rw [Finset.prod_add (fun i => A i (x i) (y i)) (fun i => B i (x i) (y i))]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]

lemma tensorMap_mono {A B : ∀ i, Mat (U i)}
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (h : ∀ i, Dom (A i) (B i)) :
    Dom (tensorMap A) (tensorMap B) := by
  let C := fun i => B i - A i
  have hc (i : I) : (C i).PosSemidef :=
    (h i).psd (symm_of_psd (ha i)) (symm_of_psd (hb i))
  have he : B = fun i => C i + A i := funext (fun i => (sub_add_cancel _ _).symm)
  rw [he, tensorMap_add]
  intro v
  rw [quad_sum]
  have hzero : ∅ ∈ (univ : Finset I).powerset := mem_powerset.mpr (empty_subset _)
  refine le_trans ?_ (single_le_sum (f := fun s =>
    quad (tensorMap fun i => if i ∈ s then C i else A i) v) ?_ hzero)
  · simp
  · intro s _
    refine quad_nonneg (tensorMap_psd ?_) v
    intro i
    split
    · exact hc i
    · exact ha i

lemma Op.gram_dom {T : Type} [Fintype T] {A : Matrix T I ℝ} {a : ℝ} (h : Op A a) :
    Dom (Aᵀ*A) (a^2 • (1 : Mat I)) := by
  intro v
  rw [quad_gram, quad_smul, quad_one]
  exact h.quad v

lemma Op.product {A : ∀ i, Matrix (V i) (U i) ℝ} {a : I → ℝ}
    (h : ∀ i, Op (A i) (a i)) : Op (tensorMap A) (∏ i, a i) := by
  have ha : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => (h i).nn
  have hm : Dom ((tensorMap A)ᵀ * tensorMap A)
      ((∏ i, a i)^2 • (1 : Mat (∀ i, U i))) := by
    rw [tensorMap_transpose, tensorMap_mul, ← tensorMap_one U, ← prod_pow,
      ← tensorMap_smul]
    refine tensorMap_mono (fun i => gram_psd _) (fun i =>
      PosSemidef.one.smul (sq_nonneg _)) (fun i v => ?_)
    rw [quad_gram, quad_smul, quad_one]
    exact (h i).quad v
  refine ⟨ha, fun v => ?_⟩
  have ht := hm v
  rw [quad_gram, quad_smul, quad_one] at ht
  rwa [vnorm_iff (mul_nonneg ha (vnorm_nn _)), mul_pow, vnorm_sq]

open ScaleCuts

variable {X : Type} [Fintype X] {μ : Law X} {u : X → ∀ i, U i → ℝ} {a : I → ℝ}

omit [∀ i, Fintype (U i)] [DecidableEq I] in
lemma independent_eq (μ : Law X) (u : X → ∀ i, U i → ℝ) :
    independent μ u = tensorMap (fun i => second μ (fun x => u x i)) := by
  ext x y
  simp only [independent, of_apply, second, tensorMap, Law.E, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, projector, vecMulVec_apply]

lemma independent_dom (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, Spread μ (fun x => u x i) (a i)) :
    Dom (independent μ u) ((∏ i, a i) • (1 : Mat (∀ i, U i))) := by
  rw [independent_eq, ← tensorMap_one U, ← tensorMap_smul]
  exact tensorMap_mono (fun i => second_psd _ _)
    (fun i => PosSemidef.one.smul (ha i)) (fun i => spread_iff.mp (h i))

lemma product_spread {C D K b ε : ℝ} {L : ℕ} (hm : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+Fintype.card I+1/b+log (2/ε))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i) : ℝ) ≤ K^D)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i, Scalar μ K b (fun x => u x i))
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, Spread μ (fun x => u x i) (a i)) :
    ∃ Δ : Mat (∀ i, U i), Δ.PosSemidef ∧ Δ.trace ≤ 2*ε^2 ∧
      Dom (second μ (fun x => product (u x)))
        ((2*(multiplier C D b)^(2*Fintype.card I) * ∏ i, a i) • 1 + Δ) := by
  have hm' := hm (X := X) (I := I) (U := U) hK hD hb hb' he he' hlarge
  have eq : (fun i j : I => Classical.propDecidable (i=j)) = (inferInstance : DecidableEq I) :=
    Subsingleton.elim _ _
  rw [eq] at hm'
  obtain ⟨Δ, hd, ht, he⟩ := hm' hU μ u hu hs
  refine ⟨Δ, hd, ht, he.trans ?_⟩
  have hp : 0 ≤ 2*(multiplier C D b)^(2*Fintype.card I) := by unfold multiplier; positivity
  have hh := ((independent_dom (μ := μ) (u := u) (a := a) ha h).scale hp).plus (Dom.refl Δ)
  rwa [smul_smul] at hh

lemma image_dom {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    {f : X → V → ℝ} {A : Matrix W V ℝ} {Δ : Mat V} {a b : ℝ}
    (ha : 0 ≤ a) (hA : Op A b) (hd : Δ.PosSemidef)
    (h : Dom (second μ f) (a • 1 + Δ)) :
    μ.E (fun x => vnorm (A *ᵥ f x)^2) ≤ (a*Fintype.card W + Δ.trace)*b^2 := by
  have he := h.pair (gram_psd A)
  have hv := hA.gram_dom.pair hd
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at hv
  rw [trace_mul_comm, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add,
    trace_smul, smul_eq_mul, ← hs2_tr, trace_mul_comm Δ] at he
  simp only [vnorm_sq, ← quad_gram, trace_second]
  linarith only [he, hv, mul_le_mul_of_nonneg_left hA.hs_bound ha]

lemma product_image {Z : Type} [Fintype Z] {A : Matrix Z (∀ i, U i) ℝ}
    {C D K R b ε : ℝ} {L : ℕ} (hm : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+Fintype.card I+1/b+log (2/ε))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i) : ℝ) ≤ K^D)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i, Scalar μ K b (fun x => u x i))
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, Spread μ (fun x => u x i) (a i)) (hA : Op A R) :
    μ.E (fun x => vnorm (A *ᵥ product (u x))^2) ≤
      (2*(multiplier C D b)^(2*Fintype.card I) * (∏ i, a i) * Fintype.card Z + 2*ε^2)*R^2 := by
  obtain ⟨Δ, hd, ht, hh⟩ := product_spread (μ := μ) (u := u) (a := a) hm hK hD hb hb' he he' hlarge hU hu hs ha h
  have hp : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => ha _
  have hz : 0 ≤ 2*(multiplier C D b)^(2*Fintype.card I) * (∏ i, a i) := by
    unfold multiplier
    positivity
  exact (image_dom (μ := μ) (f := fun x => product (u x)) hz hA hd hh).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right ht _) (sq_nonneg _))

end LogRank.ScaleModel
end

-- LogRank.ScaleCuts.Slot
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

def pullSlot (z : ∀ i, U i) (j : I) (w : ∀ i, U i) :
    U j × (∀ i, U i) := (w j, Function.update w j (z j))

omit [Fintype I] [∀ i, Fintype (U i)] in
lemma pullSlot_inj (z : ∀ i, U i) (j : I) : Function.Injective (pullSlot z j) := by
  intro f g h
  funext i
  by_cases he : i = j
  · subst i
    exact congrArg Prod.fst h
  have ht := congrFun (congrArg Prod.snd h) i
  simpa only [pullSlot,Function.update_of_ne he] using ht

def padded (z : ∀ i, U i) (j : I) (v : ∀ i, U i → ℝ) : ∀ i, U i → ℝ :=
  fun i => if i = j then fun k => if k = z i then 1 else 0 else v i

lemma padded_bound (z : ∀ i, U i) (j : I) {v : ∀ i, U i → ℝ}
    (h : ∀ i, vnorm (v i) ≤ 1) : vnorm (product (padded z j v)) ≤ 1 := by
  refine ScaleModel.product_unit fun i => ?_
  unfold padded
  split
  · simp [vnorm,dotProduct]
  exact h i

lemma padded_pull (z : ∀ i, U i) (j : I) (v w : ∀ i, U i → ℝ) :
    (push (pullSlot z j))ᵀ *ᵥ prodVec (v j) (product (padded z j w)) = mixedWord j v w := by
  funext x
  rw [push_tr_apply,prodVec,pullSlot,product,mixedWord,product]
  rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ
    (fun i => (if i = j then v i else w i) (x i)) (mem_univ j)]
  simp only [padded,ite_true,Function.update_self]
  rw [one_mul]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hn := (mem_erase.mp hi).1
  simp only [ite_eq_right hn,Function.update_of_ne hn]

def frozen (u : X → ∀ i, U i → ℝ) (j : I) (y x : X) : ∀ i, U i → ℝ :=
  fun i => if i = j then u y i else u x i

lemma split_slot (hr : Relative C L) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*4/δ))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i):ℝ) ≤ K^D) (z : ∀ i, U i) (j : I)
    (hA : Small A) (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : Scalar μ K a (fun x => u x j)) :
    (μ.E fun x => vnorm (A *ᵥ product (u x))^2) ≤ (multiplier C D a)^2 *
      (μ.E fun y => μ.E fun x => vnorm (A *ᵥ product (frozen u j y x))^2) + δ^2 := by
  have hj : (Fintype.card (U j):ℝ) ≤ K^D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (Function.update_injective z j))).trans hU
  have hb : Op (A * (push (pullSlot z j))ᵀ) 4 :=
    ((Op.of_small hA).on_right (Op.push (pullSlot_inj z j)).transpose).mono (by norm_num)
  have h := hr hk hd (le_refl 4) ha ha' hδ hδ' hL hj hU hU μ (fun x => u x j)
    (fun x => product (padded z j (u x))) _ hb.bound
    (fun x hx => ⟨hu x hx j,padded_bound z j (hu x hx)⟩) hs
  have he (x y : X) : (A * (push (pullSlot z j))ᵀ) *ᵥ
      prodVec (u y j) (product (padded z j (u x))) = A *ᵥ product (frozen u j y x) := by
    rw [← mulVec_mulVec,padded_pull]
    rfl
  have hf (x : X) : frozen u j x x = u x := by ext; simp [frozen]
  simp only [he,hf] at h
  rw [μ.E_comm μ (fun x y => vnorm (A *ᵥ product (frozen u j y x))^2)] at h
  exact h

end LogRank.ScaleCuts
end
