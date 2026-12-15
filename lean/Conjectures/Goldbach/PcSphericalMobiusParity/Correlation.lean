import Conjectures.Goldbach.PcSphericalMobiusParity.SphProof
import Conjectures.Goldbach.PcSphericalMobiusParity.Operator
import Conjectures.Goldbach.PcSphericalMobiusParity.Expense

open Finset Real PCDist Pc4
noncomputable section
namespace SpherePC

def Ready (b d h : ℕ) (E c : ℝ) :=
  200000 ≤ h ∧ ∃ (k : ℕ) (κ C M D : ℝ),
    100000 ≤ k ∧ 0 < κ ∧ 4 ≤ κ*k ∧ 2*k^2 ≤ h ∧
    1 ≤ C ∧ Single b h C ∧ Shifted b h C ∧ 0 < M ∧ Moment b d h M ∧
    0 < D ∧ DD b d h (D * exp (-κ*h)) ∧ Budget b k κ C M D E c

theorem ready {b d K : ℕ} (grh : SingleN2sSelberg.GRHProp) (hb : Cases b d K) :
    ∃ E c : ℝ, ∃ H : ℕ, 0 < E ∧ 0 < c ∧ 2 ≤ H ∧ ∀ h ≥ H, Ready b d h E c := by
  obtain ⟨κ,hκ,hd⟩ := CheckDD.independent
  obtain ⟨D,H,hD,hdd⟩ := hd b d K hb
  obtain ⟨M,hM,hm⟩ := moment_exists hb
  obtain ⟨C,T,hC,hct⟩ := sieve grh (base_large hb)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (100000:ℝ) (4/κ))
  have h1 : 100000 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have h2 : 4 ≤ κ*k := by
    rw [mul_comm,← div_le_iff₀ hκ]
    exact (le_max_right _ _).trans hk.le
  obtain ⟨E,c,hE,hc,hb'⟩ := budget (C := C) (base_large hb) (by omega : 0 < k) hκ hM hD
  refine ⟨E,c,max (max T H) (max 200000 (2*k^2)),hE,hc,by omega,?_⟩
  intro h hh
  obtain ⟨h3,h4⟩ := hct h (by omega)
  exact ⟨by omega,k,κ,C,M,D,h1,hκ,h2,by omega,hC,h3,h4,hM,hm h (by omega),hD,
    hdd h (by omega),hb'⟩

variable {h s : ℕ} {a : Cfg h} {E c : ℝ}

theorem joint_swap (f g : Pair (Fin h) → ℝ) (m : Model (Fin h)) :
    m.joint (fun r z => g z * f (m.flip r z)) =
    m.joint (fun r z => f z * g (m.flip r z)) := by
  rw [m.joint_turn univ]
  refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) (sum_congr rfl fun z hz => ?_)
  have he : m.turn univ r z = m.flip r z := by funext i; simp [Model.turn,Model.flip]
  dsimp only
  rw [he,m.flip_flip r hz,mul_comm]

theorem mean_add {α : Type} (S : Finset α) (f g : α → ℝ) :
    mean S (fun x => f x + g x) = mean S f + mean S g := by
  simp only [mean,sum_add_distrib,mul_add]

def GoodRadius (a : Cfg h) (s : ℕ) :=
  h ≤ a.J.card + h/100000 ∧ 1 ≤ s ∧ s ≤ a.J.card ∧ (a.J.card:ℝ)*a.p = s

theorem moment_bound (hready : Ready a.b a.d h E c) (hs : GoodRadius a s)
    (σ τ) {F} (hf : Flat (a.b^h) F) {G : ℕ → ℝ}
    (hg : G = primeW ∨ ∀ x < a.b^h, |G x| ≤ 1) :
    (2*s+1:ℝ)*a.mdl.joint (fun r z => a.both σ G z * a.both τ F (a.mdl.flip r z)) ≤
      E * exp (-c*s) := by
  obtain ⟨hh,k,κ,C,M,D,hk,hκ,he,hh',hC,hf',hs',hM,hm,hD,hd,hb⟩ := hready
  obtain ⟨L⟩ := blocks a hh hs.1
  obtain ⟨W,hw,hg⟩ : ∃ W, Supply a.b h C W ∧ ∀ x < a.b^h, |G x| ≤ W x := by
    rcases hg with rfl|hg
    · exact ⟨primeW,prime_supply hC hf' hs',fun n _ => (abs_of_nonneg (prime_nn n)).le⟩
    · exact ⟨fun _ => 1,unit_supply hC a.hb (by omega),hg⟩
  have hJ : a.J.card ≤ h := by simpa using card_le_univ a.J
  have hsp : (s:ℝ) ≤ a.p*h := by
    rw [← hs.2.2.2,mul_comm (a.J.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) a.hp.le
  exact (mul_le_mul_of_nonneg_left
    (raw_bound L σ τ (by omega) hf hw hg hM hm hk hκ he hD hh' hd)
    (by positivity)).trans (hb h s a.p hs.2.1 (hs.2.2.1.trans hJ) hsp)

def Avg (a : Cfg h) (s : ℕ) (σ : Fin h → ℤ) (e : ℤ) (U V : ℕ → ℝ) :=
  mean (shell a.K a.J a.o s) fun r => a.B σ e r U V ^ 2

variable {σ : Fin h → ℤ} {e : ℤ}

theorem conditioned (hs : GoodRadius a s) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (he : e = -1 ∨ e = 1) (U V) :
    Avg a s σ e U V ≤ (2*s+1:ℝ)*a.mdl.joint
      (fun r z => a.both (other σ e) V z * a.both σ U (a.mdl.flip r z)) := by
  refine (a.condition hs.2.2.1 hs.2.2.2 (fun r => a.B σ e r U V^2)
    (fun _ _ => sq_nonneg _)).trans_eq ?_
  rw [a.mdl.joint_mean]
  exact congrArg ((2*s+1:ℝ)*·) (sum_congr rfl fun r hr =>
    congrArg (wt a.mdl.prob r * ·) (Cfg.B_sq hσ he hr U V))

theorem with_prime (hr : Ready a.b a.d h E c) (hs : GoodRadius a s)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1) {F} (hf : Flat (a.b^h) F) :
    Avg a s σ e primeW F ≤ E * exp (-c*s) := by
  refine (conditioned hs hσ he _ _).trans ?_
  rw [joint_swap]
  exact moment_bound hr hs _ _ hf (Or.inl rfl)

theorem correlation (hr : Ready a.b a.d h E c) (hs : GoodRadius a s)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    {F G} (hf : Flat (a.b^h) F) (hg : ∀ x < a.b^h, |G x| ≤ 1) :
    mean (shell a.K a.J a.o s) (fun r => a.B σ e r F G ^ 2 +
      a.B σ e r primeW F ^ 2 + a.B σ e r F primeW ^ 2) ≤ 3*E * exp (-c*s) := by
  have h1 := (conditioned hs hσ he F G).trans (moment_bound hr hs _ _ hf (Or.inr hg))
  have h2 := with_prime hr hs hσ he hf
  have h3 := (conditioned hs hσ he F primeW).trans (moment_bound hr hs _ _ hf (Or.inl rfl))
  rw [mean_add,mean_add]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

end SpherePC
