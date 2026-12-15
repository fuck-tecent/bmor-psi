import Conjectures.Goldbach.PcSphericalMeanSquare.Tilt
import Conjectures.Goldbach.PcSphericalMeanSquare.PrimeCell
import Conjectures.Goldbach.PcSphericalMeanSquare.PointwiseAssembly

namespace SphMS.SpherePC
noncomputable section
open Finset Function Real Filter UniformPC PCSphere PCDist
variable {α β : Type}

theorem mean_const_le {s : Finset α} (hs : s.Nonempty) {f : α → ℝ} {M : ℝ}
    (h : ∀ x ∈ s, f x ≤ M) : mean s f ≤ M :=
  (mean_le h).trans_eq (mean_const hs M)

theorem mean_abs_le {s : Finset α} (hs : s.Nonempty) {f : α → ℝ} {M : ℝ}
    (h : ∀ x ∈ s, |f x| ≤ M) : |mean s f| ≤ M :=
  (mean_abs _ _).trans (mean_const_le hs h)

theorem mean_eq {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x = g x) :
    mean s f = mean s g := congrArg (_ * ·) (sum_congr rfl h)

theorem partition_abs [DecidableEq β] {s : Finset α} (hs : s.Nonempty)
    (key : α → β) {f : α → ℝ} {M : ℝ}
    (h : ∀ x ∈ s, |mean (s.filter (fun a => key a = key x)) f| ≤ M) :
    |mean s f| ≤ M := by
  have he : |∑ x ∈ s, f x| ≤ (s.card:ℝ)*M := by
    have ht : (s.card:ℝ)*M = ∑ _x ∈ s, M := by rw [sum_const,nsmul_eq_mul]
    rw [ht,← partition_sum s key f,← partition_sum s key (fun _ => M)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hp : 0 < ((s.filter (fun a => key a = key x)).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
    have H := h x hx
    rw [mean,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at H
    rwa [sum_const,nsmul_eq_mul]
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.card_pos
  rwa [mean,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]

theorem mean_bijection {s : Finset α} {t : Finset β} (f : α → β) (g : β → α)
    (hf : ∀ x ∈ s, f x ∈ t ∧ g (f x) = x)
    (hg : ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) (F : β → ℝ) :
    mean t F = mean s (fun x => F (f x)) := by
  have hc : s.card = t.card := card_bij' (fun x _ => f x) (fun y _ => g y)
    (fun x hx => (hf x hx).1) (fun y hy => (hg y hy).1)
    (fun x hx => (hf x hx).2) (fun y hy => (hg y hy).2)
  rw [mean,mean,hc]
  symm
  exact congrArg (_ * ·) (sum_bij' (fun x _ => f x) (fun y _ => g y)
    (fun x hx => (hf x hx).1) (fun y hy => (hg y hy).1)
    (fun x hx => (hf x hx).2) (fun y hy => (hg y hy).2) (fun _ _ => rfl))

theorem grid_ne {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → Finset α}
    (ht : ∀ i, 0 < (t i).card) : (grid t).Nonempty := by
  choose x hx using fun i => card_pos.mp (ht i)
  exact ⟨x,mem.mpr hx⟩

def mag (h : ℕ) (N : ℤ) := if N = 0 then (h:ℝ)^4 else sing N

theorem mag_one {h : ℕ} (hh : 1 ≤ h) (N) : 1 ≤ mag h N := by
  unfold mag
  split
  · exact one_le_pow₀ (Nat.one_le_cast.mpr hh)
  · next he => exact ss_one he

theorem mag_nn (h N) : 0 ≤ mag h N := by
  unfold mag
  split; positivity; exact ss_nn _

theorem mag_sq (h N) : mag h N ^ 2 ≤ bill h N := by
  unfold mag bill
  split
  · rw [← pow_mul]
  · exact ss_pow N

def cellCost (m : ℕ) := 4 * Pc4.pc m + 252 * (m:ℝ)^2 + 1

theorem cellCost_one (m) : 1 ≤ cellCost m :=
  le_add_of_nonneg_left (by have := Pc4.pc_pos m; positivity)

def weights (b h : ℕ) (q : Bool) (x : ℕ) := if q then omega_wt b h x else 1
def primeF (b h : ℕ) (q : Bool) (x : ℕ) := weights b h q x * P0 b h x
def modelF (b h : ℕ) (q : Bool) (x : ℕ) := weights b h q x * M0 b h x
def errorF (b h : ℕ) (q : Bool) (x : ℕ) := primeF b h q x - modelF b h q x

variable {b h : ℕ} {t : Fin h → Finset ℕ}

structure Frame (b : ℕ) (t : Fin h → Finset ℕ) (N e : ℤ) (Y : Plan (Fin h) → Plan (Fin h)) : Prop where
  cell : Cell b t
  size : N.natAbs ≤ 2*b^h
  sign : e = -1 ∨ e = 1
  digit : ∀ x y i, x i = y i → Y x i = Y y i
  bounds : ∀ x ∈ grid t, ∀ i, Y x i < b
  affine : ∀ x ∈ grid t, (value b (Y x):ℤ) = N + e * value b x

def Estimate (b h : ℕ) (C : ℝ) (W : ℕ → ℝ) :=
  ∀ (t : Fin h → Finset ℕ) (N e : ℤ) (Y : Plan (Fin h) → Plan (Fin h)),
    Frame b t N e Y → |mean (grid t) (fun x => W (value b x) * W (value b (Y x)))| ≤ C * mag h N

theorem Cell.ne (ht : Cell b t) : (grid t).Nonempty := grid_ne fun i => (ht i).2.1

theorem weights_bound (hb : 100 ≤ b) (hh : 2 ≤ h) (q x) :
    0 ≤ weights b h q x ∧ weights b h q x ≤ 2 := by
  cases q
  · norm_num [weights]
  · exact omega_wt_bounds hb hh

theorem primeF_bound (hb : 100 ≤ b) (hh : 2 ≤ h) (q x) :
    |primeF b h q x| ≤ 2 * Pc4.primeW x := by
  obtain ⟨h1,h2⟩ := weights_bound hb hh q x
  unfold primeF P0
  rw [abs_mul,abs_of_nonneg h1]
  apply mul_le_mul h2 _ (abs_nonneg _) (by norm_num)
  split
  · exact le_of_eq (abs_of_nonneg (prime_nn _))
  · rw [abs_zero]; exact prime_nn _

theorem log_late (hb : 100 ≤ b) : ∀ᶠ h : ℕ in atTop,
    4 * log (↑(b^h:ℕ):ℝ)^2 ≤ (h:ℝ)^4 ∧ PCFourier.logs (b^h)^3 ≤ (h:ℝ)^4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(log b)^2 + (3*log b)^3)
  have hl := log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ b))
  filter_upwards [eventually_ge_atTop (max n 1)] with h hh
  have hn' := hn.le.trans (Nat.cast_le.mpr (show n ≤ h by omega))
  have hh' : (1:ℝ) ≤ h := Nat.one_le_cast.mpr (by omega)
  unfold PCFourier.logs
  rw [Nat.cast_pow,log_pow]
  constructor
  · have he : 4*(log b)^2 ≤ (h:ℝ)^2 :=
      (show 4*(log b)^2 ≤ h by linarith [show 0 ≤ (3*log b)^3 by positivity]).trans
        (le_self_pow₀ hh' (by decide))
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (h:ℝ))]
  · have he : (3*log b)^3 ≤ (h:ℝ) := by linarith [sq_nonneg (log b)]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (h:ℝ)^3 by positivity)]

theorem prime_est (grh : SingleN2sSelberg.GRHProp) (hb : 100 ≤ b) :
    ∀ᶠ h : ℕ in atTop, ∀ q, Estimate b h (cellCost (Pc4.inflation b)) (primeF b h q) := by
  filter_upwards [prime_late grh hb,log_late hb,eventually_ge_atTop (2:ℕ)] with h hp hl hh
  intro q t N e Y hf
  have hv (x) (hx : x ∈ grid t) := value_lt _ _ (hf.cell.lt hx)
  have hy (x) (hx : x ∈ grid t) := value_lt _ _ (hf.bounds x hx)
  have hr (x y) : |primeF b h q x * primeF b h q y| ≤
      4 * (Pc4.primeW x * Pc4.primeW y) := by
    rw [abs_mul]
    exact (mul_le_mul (primeF_bound hb hh q x) (primeF_bound hb hh q y) (abs_nonneg _)
      (mul_nonneg (by norm_num) (prime_nn _))).trans_eq (by ring)
  by_cases hn : N = 0
  · rw [mag,ite_eq_left hn]
    refine mean_abs_le hf.cell.ne fun x hx => (hr _ _).trans ?_
    have hxy := mul_le_mul (prime_ub (hv x hx)) (prime_ub (hy x hx)) (prime_nn _)
      ((prime_nn _).trans (prime_ub (hv x hx)))
    rw [← sq] at hxy
    exact (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 4)).trans
      (hl.1.trans (le_mul_of_one_le_left (by positivity) (cellCost_one _)))
  refine (mean_abs _ _).trans ((mean_le (fun x _ => hr (value b x) (value b (Y x)))).trans ?_)
  rw [mean_mul,mag,ite_eq_right hn]
  have hpair := hp t N e (fun x => value b (Y x)) hf.cell hn hf.size hf.sign
    (fun x hx => ⟨hf.affine x hx,hy x hx⟩)
  have hmean : mean (grid t) (fun x => Pc4.primeW (value b x) * Pc4.primeW (value b (Y x))) ≤
      Pc4.pc (Pc4.inflation b) * sing N := by
    rw [mean,inv_mul_le_iff₀ (Nat.cast_pos.mpr hf.cell.ne.card_pos),mul_comm,sing,ite_eq_right hn]
    exact hpair
  refine (mul_le_mul_of_nonneg_left hmean (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold cellCost; linarith [sq_nonneg ((Pc4.inflation b):ℝ)])
    (ss_nn _)

end
end SphMS.SpherePC
