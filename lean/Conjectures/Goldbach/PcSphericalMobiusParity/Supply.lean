import Conjectures.Goldbach.PcSphericalMobiusParity.Windows
import Conjectures.Goldbach.PcSphericalMobiusParity.Second

open Finset Real PCDist Pc4
noncomputable section
namespace SpherePC

def scale (b : ℕ) := 1 + log b

theorem scale_ge {b : ℕ} (hb : 100 ≤ b) : 1 ≤ scale b :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast (show 1 ≤ b by omega)))

structure Supply (b h : ℕ) (C : ℝ) (W : ℕ → ℝ) : Prop where
  hc : 1 ≤ C
  nn : ∀ n, 0 ≤ W n
  point : ∀ n < b^h, W n ≤ scale b * h
  first : ∀ t : Fin h → Finset ℕ, Regular b t →
    ∑ x ∈ grid t, W (value b x) ≤ C * (grid t).card
  second : ∀ (t : Fin h → Finset ℕ) (hp : 0 < h) (N : ℤ) (Y : (Fin h → ℕ) → ℕ),
    Regular b t → N ≠ 0 → Even N → N.natAbs ≤ 2*b^h →
    (∃ u ∈ t ⟨0,hp⟩, u.Coprime b ∧ Int.gcd (N + (u:ℤ)) (b:ℤ) = 1) →
    (∀ x ∈ grid t, (Y x:ℤ) = N + (value b x:ℤ) ∧ Y x < b^h) →
    (∑ x ∈ grid t, W (value b x) * W (Y x)) ≤ C * sing N.natAbs * (grid t).card

variable {b h : ℕ} {C : ℝ}

theorem prime_supply (hc : 1 ≤ C) (hs : Single b h C) (hp : Shifted b h C) :
    Supply b h C primeW := by
  refine ⟨hc,prime_nn,?_,hs,hp⟩
  intro n hn
  refine (prime_ub hn).trans ?_
  rw [Nat.cast_pow,log_pow,scale]
  linarith [Nat.cast_nonneg (α:=ℝ) h]

theorem unit_supply (hc : 1 ≤ C) (hb : 100 ≤ b) (hh : 0 < h) :
    Supply b h C (fun _ => 1) := by
  refine ⟨hc,fun _ => zero_le_one,fun _ _ => one_le_mul_of_one_le_of_one_le
    (scale_ge hb) (Nat.one_le_cast.mpr hh),?_,?_⟩
  · intro t _
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact le_mul_of_one_le_left (by positivity) hc
  · intro t _ N _ _ _ _ _ _ _
    rw [one_mul,sum_const,nsmul_eq_mul,mul_one]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc (sing_one N.natAbs))

namespace Cfg
variable {a : Cfg h} {W : ℕ → ℝ}

theorem dest_first (σ) (hw : Supply a.b h C W)
    {r} (hr : r ∈ grid a.mdl.plans) :
    (∑ w ∈ grid (a.mdl.digits r), W (a.dest σ r w)) ≤ C * (grid (a.mdl.digits r)).card := by
  rw [a.window_sum σ hr (le_refl r),← a.window_card σ hr (le_refl r)]
  refine le_trans (le_of_eq ?_) (hw.first _ (a.regular_window σ hr (le_refl r)))
  refine sum_congr rfl fun x hx => ?_
  rw [dest,((a.window_bij σ hr (le_refl r)).2 x hx).2]

theorem dest_second (L : Blocks a) (σ) (hp : 0 < h) (hw : Supply a.b h C W)
    {r} (hr : r ∈ grid a.mdl.plans) {u v} (hu : u ∈ L.marks) (hv : v ∈ L.marks)
    (hne : u ≠ v) :
    let s := trial r u
    let t := trial r v
    let R := topPlan r s t
    (∑ w ∈ grid (a.mdl.digits R), W (a.dest σ s w) * W (a.dest σ t w)) ≤
      C * sing (a.diff σ r u v).natAbs * (grid (a.mdl.digits r)).card := by
  intro s t R
  let N := a.diff σ r u v
  let j : Fin h := ⟨0,hp⟩
  have hR := a.top_ok hr (a.trial_ok hr u) (a.trial_ok hr v)
  have hle : s ≤ R := fun i => le_sup_of_le_right (le_max_left _ _)
  have h0 : R j = s j := by
    simp only [R,s,t,topPlan,j,L.zero hu r hp,L.zero hv r hp,max_self]
  have hU : ∃ x ∈ a.window σ s R j, x.Coprime a.b ∧ Int.gcd (N + (x:ℤ)) (a.b:ℤ) = 1 := by
    have h1 : a.len R j = a.len s j := by simp only [len,h0]
    have h2 : 2 ≤ a.len s j := by
      have h3 : 24*a.b ≤ 25*a.len R j := a.length_lb hR j
      have := a.hb; omega
    obtain ⟨x,hx,hcop⟩ := win_unit (σ j) (a.len_le s j) h2
    refine ⟨x,by rwa [window,h1],hcop,?_⟩
    have hvd : (a.b:ℤ) ∣ N := diff_dvd L σ r hu hv
    obtain ⟨k,hk⟩ := hvd
    rw [hk,add_comm,Int.gcd_add_mul_left_left]
    exact_mod_cast hcop
  let Y := fun x => a.dest σ t (a.undo σ s x)
  have hY (x) (hx : x ∈ grid (a.window σ s R)) :
      (Y x:ℤ) = N + (value a.b x:ℤ) ∧ Y x < a.b^h := by
    obtain ⟨hm,he⟩ := (a.window_bij σ hR hle).2 x hx
    obtain ⟨h1,h2,h3⟩ := a.top_mem.mp hm
    refine ⟨?_,a.dest_lt σ h3⟩
    have hd := shifted_dest L σ hr hu hv h1 h2 h3
    have he' : a.dest σ s (a.undo σ s x) = value a.b x := congrArg (value a.b) he
    rw [he'] at hd
    exact hd
  obtain ⟨hsize,hn⟩ := diff_size L σ hr hu hv
  have hb := hw.second _ hp N Y (a.regular_window σ hR hle) (mt hn.mp hne)
    (diff_even L σ r hu hv) hsize hU hY
  rw [a.window_sum σ hR hle]
  have hc := hw.hc
  have hs := sing_one N.natAbs
  refine le_trans (le_trans (le_of_eq ?_) hb) ?_
  · refine sum_congr rfl fun x hx => ?_
    have he' : a.dest σ s (a.undo σ s x) = value a.b x :=
      congrArg (value a.b) ((a.window_bij σ hR hle).2 x hx).2
    rw [he']
  · rw [a.window_card σ hR hle]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun w hw =>
      (a.top_mem.mp hw).1)) (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hs))

end Cfg
end SpherePC
