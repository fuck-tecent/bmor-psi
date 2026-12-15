import Conjectures.Goldbach.PcSphericalMeanSquare.Cyclic1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseParityFiberConditionalBound

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ : Type} [DecidableEq γ] {s : Finset α} {t : Finset β} {k : α × β → γ}

def tens (f : α → ℝ) (g : β → ℝ) (u : α × β) := f u.1 * g u.2

theorem tens_energy (s : Finset α) (t : Finset β) (k : α × β → γ) (f : α → ℝ) (g : β → ℝ) :
    let A := pr (s ×ˢ t) k (tens f g)
    pairing s t f g (fun x y => A (x,y)) =
      mean (s ×ˢ t) (fun u => A u ^ 2) := by
  intro A
  have h : (∑ u ∈ s ×ˢ t, tens f g u * A u) = ∑ u ∈ s ×ˢ t, A u ^ 2 := by
    simp only [sq]
    have hh := perp (tens f g) (pr_st (s ×ˢ t) k (tens f g))
    simp only [sub_mul,sum_sub_distrib,sub_eq_zero] at hh
    exact hh
  rw [mean,← h]
  change _ = mean (s ×ˢ t) (fun u => tens f g u * A u)
  rw [mean_prod,avg_swap]
  refine avg_congr fun y _ => ?_
  rw [← avg_mul']
  exact avg_congr fun x _ => by dsimp [tens]; ring

theorem get_test {f : α → ℝ} {g : β → ℝ} {u : α × β → ℝ} (hu : stable (s ×ˢ t) k u)
    {r : ℕ} {M : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (hb : (pairing s t f g (fun x y => pr (s ×ˢ t) k (tens f g) (x,y)) ^ 2)^r ≤
      (M ^ 2)^r) :
    tst (s ×ˢ t) (tens f g) u ≤ ((s ×ˢ t).card:ℝ) * M := by
  rw [← tst_move _ hu]
  refine (tst_le ..).trans ?_
  have H := le_of_pow_le_pow_left₀ hr.ne' (sq_nonneg M) hb
  have h1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hm H
  rw [tens_energy] at h1
  by_cases he : (s ×ˢ t).Nonempty
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr he.card_pos)).mp h1
  · simp [not_nonempty_iff_eq_empty.mp he,en]

variable {h r d : ℕ} {S T : Box h} {V : Finset (Fin h)}
  {q D M : ℝ} {f g : (Fin h → ℕ) → ℝ}

def Gaps (r d : ℕ) (S T : Box h) (V : Finset (Fin h)) (q : ℝ) :=
  ∀ i ∈ Vᶜ, Gap (rows r S T i) (mk d (Equiv.refl _)) (mk d (finRotate r)) (wk d) q

theorem bound_cycle (hp : Pinned S T V) (hv : V.card ≤ h/20000)
    (hf : ∀ u ∈ grid S ×ˢ grid T, |tens f g u| ≤ 1)
    (hs : (grid S).Nonempty) (ht : (grid T).Nonempty)
    (hq : 0 ≤ q) (hd : 0 < D) (hm : 0 ≤ M)
    (hg : Gaps r d S T V q)
    (hu : ∀ U : Finset (Fin h), Uᶜ.card ≤ h/10000 → U ⊆ Vᶜ → Dual S T d r U (tens f g) M)
    (hcost : q^(h/20000) + 2^h * M ≤ D^2) :
    cycMean (grid S) (kernel (grid T)
      (fun x y => pr (grid S ×ˢ grid T) (tags d V) (tens f g) (x,y))) r ≤ D := by
  rw [← matrix_mean,mean]
  have he : (grid (rows r S T)).Nonempty := by
    rw [← card_pos,(matChart S T (finRotate r)).card,cube,grid,Fintype.card_piFinset]
    exact prod_pos fun _ _ => card_pos.mpr (hs.product ht)
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr he.card_pos),mul_comm _ D]
  refine lift_scaled hq (by positivity) hd hg (fixed_batch (finRotate r)) (fixed_batch _)
    (batch_low hp hv hu) (batch_en hf) (batch_en hf) ?_
  have he' : (2:ℝ)^Vᶜ.card ≤ 2^h :=
    pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ Vᶜ)
  have h1 := (add_le_add le_rfl (mul_le_mul_of_nonneg_right he' hm)).trans hcost
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h1
    (Nat.cast_nonneg (α := ℝ) (grid (rows r S T)).card))

theorem combine {k : ℕ} {A : ℝ} (hp : Pinned S T V) (hv : V.card ≤ h/20000)
    (hf : ∀ u ∈ grid S, |f u| ≤ 1) (hg : ∀ u ∈ grid T, |g u| ≤ 1)
    (hs : (grid S).Nonempty) (ht : (grid T).Nonempty)
    (hq : 0 ≤ q) (hd : 0 < A) (hm : 0 ≤ M)
    (hgap : Gaps (2^(k+1)) d S T V q)
    (hu : ∀ U : Finset (Fin h), Uᶜ.card ≤ h/10000 → U ⊆ Vᶜ → Dual S T d (2^(k+1)) U (tens f g) M)
    (hc : q^(h/20000) + 2^h * M ≤ ((A^2)^(2^(k+1)))^2)
    (u) (hu' : stable (grid S ×ˢ grid T) (tags d V) u) :
    tst (grid S ×ˢ grid T) (tens f g) u ≤ ((grid S ×ˢ grid T).card:ℝ) * A := by
  have hh (p) (h : p ∈ grid S ×ˢ grid T) : |tens f g p| ≤ 1 := by
    rw [tens,abs_mul]
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact (mul_le_mul (hf _ h1) (hg _ h2) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  refine get_test hu' (by positivity : 0 < 2^(k+1)) hd.le ?_
  exact (cyclic _ hs ht hf hg k).trans (bound_cycle hp hv hh hs ht hq (by positivity) hm hgap hu hc)

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC
noncomputable section
namespace CheckDD

variable {α β γ δ : Type} [DecidableEq β] [DecidableEq δ]
def mass (s : Finset α) (k : α → β) (f : α → ℂ) : ℝ :=
  ∑ v ∈ s.image k, ‖∑ x ∈ s.filter (fun x => k x = v), f x‖

theorem mass_le_iff (s : Finset α) (k : α → β) (f : α → ℂ) (M : ℝ) :
    mass s k f ≤ (s.card:ℝ) * M ↔
    ∑ x ∈ s, (((fiber s k x).card:ℝ)⁻¹ * ‖∑ y ∈ fiber s k x, f y‖) ≤ (s.card:ℝ)*M := by
  rw [← partition_sum s k]
  have he (v : β) (hv : v ∈ s.image k) :
      ∑ x ∈ s.filter (fun x => k x = v), (((fiber s k x).card:ℝ)⁻¹ * ‖∑ y ∈ fiber s k x, f y‖) =
      ‖∑ x ∈ s.filter (fun x => k x = v), f x‖ := by
    let t := s.filter (fun x => k x = v)
    have hh : t.Nonempty := by
      obtain ⟨x,hx,he⟩ := mem_image.mp hv
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    have hc : (t.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.card_pos.ne'
    rw [sum_congr (g := fun _ => (t.card:ℝ)⁻¹ * ‖∑ y ∈ t, f y‖) rfl
      (fun x hx => by simp only [fiber,(mem_filter.mp hx).2,t]),
      sum_const,nsmul_eq_mul,mul_inv_cancel_left₀ hc]
  rw [sum_congr rfl he]; rfl

theorem dual_mass {s : Finset α} {k : α → β} {f g : α → ℝ}
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : stable s k g) :
    tst s f g ≤ mass s k (fun x => (f x:ℂ)) := by
  rw [tst,mass,← partition_sum s k]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  let T := s.filter (fun x => k x = k a)
  have hh : |∑ x ∈ T, f x| ≤ (T.card:ℝ) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (g := fun _ => 1) (fun x hx => hf x (mem_filter.mp hx).1)).trans_eq
      (by simp [T])
  have he : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  have hh' : (∑ x ∈ T, f x)^2 ≤ (T.card:ℝ)*|∑ x ∈ T, f x| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  rw [sum_congr (g := fun x => 2*f x*g a - g a ^ 2) rfl
    (fun x hx => by rw [hg a ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2]),
    sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ he
  nlinarith only [hh',sq_nonneg ((∑ x ∈ T, f x) - T.card * g a)]

theorem mass_pair (s : Finset α) (t : Finset γ) (k : α → β) (l : γ → δ)
    (f : α → ℂ) (g : γ → ℂ) :
    mass (s ×ˢ t) (fun z => (k z.1,l z.2)) (fun z => f z.1 * g z.2) =
      mass s k f * mass t l g := by
  have he : (s ×ˢ t).image (fun z => (k z.1,l z.2)) = s.image k ×ˢ t.image l := by
    ext ⟨x,y⟩
    simp only [mem_image,mem_product,Prod.exists,Prod.mk.injEq]
    grind
  rw [mass,he,sum_product,mass,mass,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hp : (s ×ˢ t).filter (fun z => (k z.1,l z.2) = (v,w)) =
      s.filter (fun x => k x = v) ×ˢ t.filter (fun y => l y = w) := by
    ext z; simp [and_assoc,and_left_comm,and_comm]
  rw [hp,sum_product,← norm_mul,sum_mul]
  simp only [mul_sum]

theorem mass_cube (s : Finset α) (k : α → β) (f : α → ℂ) (r : ℕ) :
    mass (cube s r) (multi k) (fun z => ∏ j, f (z j)) = mass s k f ^ r := by
  have he : (cube s r).image (multi k) = cube (s.image k) r := by
    ext z
    rw [mem_image,cube,cube,mem]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact fun j => mem_image_of_mem k (mem.mp hx j)
    · intro hz
      choose x hx he using fun j => mem_image.mp (hz j)
      exact ⟨x,mem.mpr hx,funext he⟩
  rw [mass,he]
  have h (z : Fin r → β) : (cube s r).filter (fun x => multi k x = z) =
      grid fun j => s.filter (fun y => k y = z j) := by
    ext x; simp only [cube,mem_filter,mem,multi,funext_iff,forall_and]
  calc
    _ = ∑ z ∈ cube (s.image k) r, ∏ j, ‖∑ y ∈ s.filter (fun y => k y = z j), f y‖ := by
      refine sum_congr rfl fun z _ => ?_
      rw [h,grid,← prod_univ_sum (fun j => s.filter (fun y => k y = z j))
        (fun _ => f),norm_prod]
    _ = ∏ _j : Fin r, mass s k f := (prod_univ_sum (fun _ : Fin r => s.image k)
      (fun _ a => ‖∑ y ∈ s.filter (fun y => k y = a), f y‖)).symm
    _ = _ := by simp

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC
noncomputable section
namespace CheckDD

variable {h N : ℕ}

theorem e_unit (r : ℝ) : Dp.e r = 1 ↔ ∃ n : ℤ, r = (n:ℝ) := by
  have hk : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : ((2*Real.pi*r:ℝ):ℂ)*Complex.I = (r:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  unfold Dp.e
  rw [Complex.exp_eq_one_iff,he]
  exact exists_congr fun n => by rw [mul_left_inj' hk, ←Complex.ofReal_intCast, Complex.ofReal_inj]

theorem e_pow (r : ℝ) (n : ℕ) : Dp.e r ^ n = Dp.e (n*r) := by
  unfold Dp.e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ezero : Dp.e 0 = 1 := by simp [Dp.e]

theorem finite_orth {x y : ℤ} (hp : 0 < N) (hl : -(N:ℤ) < x-y) (hh : x-y < N) :
    ∑ j ∈ range N, Dp.e ((j:ℝ)/N * ((x:ℝ)-y)) = if x = y then (N:ℂ) else 0 := by
  by_cases he : x = y
  · simp [he,ezero]
  rw [ite_eq_right he]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp
  let r := ((x:ℝ)-y)/N
  have hz : Dp.e r ≠ 1 := by
    intro ha
    obtain ⟨m,hm⟩ := (e_unit r).mp ha
    have h1 : (-1:ℝ) < m := by
      rw [← hm]
      apply (lt_div_iff₀ hn).mpr
      rw [neg_one_mul]
      exact_mod_cast hl
    have h2 : (m:ℝ) < 1 := by
      rw [← hm]
      apply (div_lt_iff₀ hn).mpr
      rw [one_mul]
      exact_mod_cast hh
    have h1' : -1 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    rw [show m = 0 by omega,Int.cast_zero] at hm
    exact he (by exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right hn.ne'))
  have hw : Dp.e r ^ N = 1 := by
    rw [e_pow,e_unit]
    exact ⟨x-y,by unfold r;rw [mul_div_cancel₀ _ hn.ne'];push_cast;rfl⟩
  have eq (j : ℕ) : Dp.e ((j:ℝ)/N * ((x:ℝ)-y)) = Dp.e r ^ j := by
    rw [e_pow];congr 1;unfold r;ring
  simp only [eq]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
  rw [geom_sum_mul,hw,sub_self]

theorem e_sum {ι : Type} (t : Finset ι) (u : ι → ℝ) :
    Dp.e (∑ i ∈ t, u i) = ∏ i ∈ t, Dp.e (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ezero]
  | @insert i t hi ih => rw [sum_insert hi,prod_insert hi,Dp.e_add',ih]

def freq (h N : ℕ) := cube (range N) h
def pat (h T : ℕ) := cube (Icc (-(T:ℤ)) T) h
def arg (N : ℕ) (j : Fin h → ℕ) (x : Fin h → ℤ) :=
  ∑ i, (j i:ℝ)/N * (x i:ℝ)
def chi (N : ℕ) (j : Fin h → ℕ) (x : Fin h → ℤ) := Dp.e (arg N j x)

theorem pat_card (h T : ℕ) : (pat h T).card = (2*T+1)^h := by
  have ht : (Icc (-(T:ℤ)) T).card = 2*T+1 := by rw [Int.card_Icc];omega
  simp [pat,cube,grid,Fintype.card_piFinset,ht]

theorem freq_card (h N : ℕ) : (freq h N).card = N^h := by
  simp [freq,cube,grid,Fintype.card_piFinset]

theorem orth {T : ℕ} {x y : Fin h → ℤ} (hx : x ∈ pat h T) (hy : y ∈ pat h T) :
    let L := 2*T+1
    ∑ j ∈ freq h L, chi L j x * Dp.e (-arg L j y) =
      if x = y then ((L^h:ℕ):ℂ) else 0 := by
  intro L
  have he (j) : chi L j x * Dp.e (-arg L j y) =
      ∏ i, Dp.e ((j i:ℝ)/L * ((x i:ℝ)-y i)) := by
    rw [chi,← Dp.e_add',← e_sum,arg,arg,← sub_eq_add_neg,← sum_sub_distrib]
    simp only [mul_sub]
  simp only [he,freq,cube,grid,← prod_univ_sum (fun _ : Fin h => range L)
    (fun i j => Dp.e ((j:ℝ)/L * ((x i:ℝ)-y i)))]
  have ht (i) : ∑ j ∈ range L, Dp.e ((j:ℝ)/L * ((x i:ℝ)-y i)) =
      if x i = y i then (L:ℂ) else 0 := by
    have := mem_Icc.mp (mem.mp hx i)
    have := mem_Icc.mp (mem.mp hy i)
    exact finite_orth (by omega) (by omega) (by omega)
  simp only [ht]
  split
  · next e => simp [e]
  · next e =>
    obtain ⟨i,h⟩ := not_forall.mp (mt funext e)
    exact prod_eq_zero (mem_univ i) (ite_eq_right h)

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} [DecidableEq β] {h T : ℕ} {s : Finset α} {z : α → Fin h → ℤ}

theorem one_bound (hz : ∀ x ∈ s, z x ∈ pat h T) (f : α → ℂ) {v} (hv : v ∈ pat h T) :
    let L := 2*T+1
    (((L^h:ℕ):ℝ)) * ‖∑ x ∈ s.filter (fun x => z x = v), f x‖ ≤
      ∑ j ∈ freq h L, ‖∑ x ∈ s, f x * chi L j (z x)‖ := by
  intro L
  have he : ((L^h:ℕ):ℂ) * ∑ x ∈ s.filter (fun x => z x = v), f x =
      ∑ j ∈ freq h L, (∑ x ∈ s, f x * chi L j (z x)) * Dp.e (-arg L j v) := by
    simp only [sum_mul,sum_filter,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp only [mul_assoc,← mul_sum,orth (hz x hx) hv,L]
    split <;> ring
  rw [← Complex.norm_natCast,← norm_mul,he]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl (fun j _ => by rw [norm_mul,Dp.e_norm',mul_one])

theorem invert_mass (k : α → β) (hz : ∀ x ∈ s, z x ∈ pat h T) (f : α → ℂ) {M : ℝ}
    (hm : ∀ j ∈ freq h (2*T+1),
      mass s k (fun x => f x * chi (2*T+1) j (z x)) ≤ M) :
    mass s (fun x => (k x,z x)) f ≤ (((2*T+1)^h:ℕ):ℝ) * M := by
  let L := 2*T+1
  have hs : s.image (fun x => (k x,z x)) ⊆ s.image k ×ˢ pat h T := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,hz x hx⟩
  unfold mass
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans ?_
  rw [sum_product]
  calc
    _ ≤ ∑ u ∈ s.image k, ∑ j ∈ freq h L, ‖∑ x ∈ s.filter (fun x => k x = u),
        f x * chi L j (z x)‖ := by
      refine sum_le_sum fun u _ => ?_
      have hp : 0 < ((L^h:ℕ):ℝ) := by unfold L;positivity
      apply le_of_mul_le_mul_left _ hp
      rw [mul_sum]
      conv_rhs =>
        lhs
        rw [show (((L^h:ℕ):ℝ)) = ((pat h T).card:ℝ) by rw [pat_card]]
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun v hv => ?_
      have h1 := one_bound (s := s.filter fun x => k x = u) (z := z)
        (fun x hx => hz x (mem_filter.mp hx).1) f hv
      simpa only [filter_filter,Prod.mk.injEq,L] using h1
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (s := freq h L) (g := fun _ => M) hm).trans_eq (by
        rw [sum_const,nsmul_eq_mul,freq_card])

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC
noncomputable section
namespace CheckDD

variable {h r b d : ℕ} {S T : Box h} {f g : (Fin h → ℕ) → ℝ} {U : Finset (Fin h)}

def theta (N : ℕ) (U : Finset (Fin h)) (j : Fin h → ℕ) (i : Fin h) :=
  if i ∈ U then (j i:ℝ)/N else 0

def phased (f : (Fin h → ℕ) → ℝ) (θ : Fin h → ℝ) (x : Fin h → ℕ) :=
  (f x:ℂ) * Dp.e (∑ i, θ i * (x i:ℝ))

theorem phased_pair (N : ℕ) (U : Finset (Fin h)) (j : Fin h → ℕ) (x : Two h) :
    ((tens f g x):ℂ) * chi N j (delta U x) =
    phased f (theta N U j) x.1 * phased g (-theta N U j) x.2 := by
  rw [phased,phased,mul_mul_mul_comm,← Dp.e_add',← sum_add_distrib,
    tens,Complex.ofReal_mul,chi]
  congr 2
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [theta,delta,hi] <;> ring

theorem phased_all (N : ℕ) (U : Finset (Fin h)) (j : Fin h → ℕ) (x : Fin r → Two h) :
    ((copies (tens f g) x):ℂ) * chi N j (sumD U x) =
    ∏ i, phased f (theta N U j) (x i).1 * phased g (-theta N U j) (x i).2 := by
  simp only [← phased_pair,copies,Complex.ofReal_prod,prod_mul_distrib,chi,← e_sum]
  congr 2
  simp only [arg,sumD,Finset.sum_apply,Int.cast_sum,mul_sum]
  exact sum_comm

theorem sumD_pat (hs : ∀ x ∈ grid S, ∀ i, x i < b) (ht : ∀ x ∈ grid T, ∀ i, x i < b)
    {z : Fin r → Two h} (hz : z ∈ cube (grid S ×ˢ grid T) r) :
    sumD U z ∈ pat h (r*b) := by
  refine mem.mpr fun i => mem_Icc.mpr ?_
  have he (j) : |delta U (z j) i| ≤ (b:ℤ) := by
    obtain ⟨h1,h2⟩ := mem_product.mp (mem.mp hz j)
    have h1 := hs _ h1 i
    have h2 := ht _ h2 i
    rw [abs_le];unfold delta;split <;> omega
  rw [← abs_le,sumD,Finset.sum_apply]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => he j)).trans_eq (by simp))

def Small (S : Box h) (d : ℕ) (U : Finset (Fin h)) (f : (Fin h → ℕ) → ℝ) (M : ℝ) :=
  ∀ θ, mass (grid S) (narrow d U) (phased f θ) ≤ ((grid S).card:ℝ)*M

def cost (r b h : ℕ) (M : ℝ) := (((2*(r*b)+1)^h:ℕ):ℝ) * (M*M)^r

theorem factor {M : ℝ}
    (hs : ∀ x ∈ grid S, ∀ i, x i < b) (ht : ∀ x ∈ grid T, ∀ i, x i < b)
    (hf : ∀ x ∈ grid S, |f x| ≤ 1) (hg : ∀ x ∈ grid T, |g x| ≤ 1)
    (hm : 0 ≤ M) (hF : Small S d U f M) (hG : Small T d U g M) :
    Dual S T d r U (tens f g) (cost r b h M) := by
  unfold Dual
  intro W u hu
  have h0 (z) (hz : z ∈ W) : |copies (tens f g) z| ≤ 1 := by
    rw [copies,abs_prod]
    refine (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
    intro j _
    obtain ⟨h1,h2⟩ := mem_product.mp (mem.mp hz j)
    rw [tens,abs_mul]
    exact (mul_le_mul (hf _ h1) (hg _ h2) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  refine (dual_mass h0 hu).trans ?_
  rw [cost,mul_left_comm]
  apply invert_mass (multi (bucket d U)) (z := sumD U) (fun _ hz => sumD_pat hs ht hz)
  intro j _
  let θ := theta (2*(r*b)+1) U j
  simp only [phased_all]
  change mass (cube (grid S ×ˢ grid T) r) (multi (bucket d U))
    (fun z => ∏ i, phased f θ (z i).1 * phased g (-θ) (z i).2) ≤ _
  rw [mass_cube (grid S ×ˢ grid T) (bucket d U) (fun x => phased f θ x.1 * phased g (-θ) x.2)]
  unfold bucket
  rw [
mass_pair _ _ _ _ (phased f θ) (phased g (-θ))]
  have he : W.card = ((grid S).card * (grid T).card)^r := by
    simp [W,cube,grid,Fintype.card_piFinset]
  rw [he,Nat.cast_pow,Nat.cast_mul,← mul_pow,mul_mul_mul_comm]
  exact pow_le_pow_left₀ (by unfold mass;positivity)
    (mul_le_mul (hF θ) (hG (-θ)) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) r

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC PCDist
noncomputable section
namespace CheckDD

variable {α β : Type} [DecidableEq β]

theorem mass_l2 {s : Finset α} {k : α → β} {f : α → ℂ} {M : ℝ} (hn : s.Nonempty)
    (h : (((s.card:ℝ)⁻¹ * ∑ v ∈ s.image k,
      let t := s.filter fun y => k y = v
      (t.card:ℝ) * ‖(t.card:ℂ)⁻¹ * ∑ y ∈ t, f y‖^2) ^ (1/2:ℝ)) ≤ M) :
    mass s k f ≤ (s.card:ℝ) * M := by
  let V := fun x => ((fiber s k x).card:ℝ)⁻¹ * ‖∑ y ∈ fiber s k x, f y‖
  have he : ∑ x ∈ s, V x ^ 2 = ∑ v ∈ s.image k,
      let t := s.filter fun y => k y = v
      (t.card:ℝ) * ‖(t.card:ℂ)⁻¹ * ∑ y ∈ t, f y‖^2 := by
    rw [← partition_sum s k]
    refine sum_congr rfl fun v hv => ?_
    dsimp only
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => by
      simp only [V,fiber,(mem_filter.mp hy).2,norm_mul,norm_inv,Complex.norm_natCast]
  rw [← he,← Real.sqrt_eq_rpow] at h
  rw [mass_le_iff,← inv_mul_le_iff₀ (Nat.cast_pos.mpr hn.card_pos)]
  exact (Real.le_sqrt_of_sq_le (avgsq hn V)).trans h

variable {h b d : ℕ} {F : ℕ → ℝ} {U : Finset (Fin h)} {S : Box h}

def gain (b h : ℕ) := ((b^h:ℕ):ℝ)^(-(1/3000:ℝ))
def read (b : ℕ) (F : ℕ → ℝ) (x : Fin h → ℕ) := F (value b x)
def frozen (U : Finset (Fin h)) (x : Fin h → ℕ) := fun i => if i ∈ U then 0 else x i
def subBox (S : Box h) (U : Finset (Fin h)) (x : Fin h → ℕ) : Box h :=
  fun i => if i ∈ U then S i else {x i}

theorem parity_small (hb : 100 ≤ b) (hu : Uᶜ.card ≤ h/10000)
    (hlt : ∀ i, ∀ a ∈ S i, a < b) (hf : Flat (b^h) F)
    (hl : ∀ i ∈ U, ∃ s m, Dp.Valid b d m ∧ S i = Ico s (s+m))
    (θ : Fin h → ℝ) {x} (hx : x ∈ grid S) :
    let T := grid (subBox S U x)
    mass T (Dp.proj d) (phased (read b F) θ) ≤ (T.card:ℝ)*gain b h := by
  intro T
  have hp : x ∈ T := mem.mpr fun i => by
    unfold subBox;split
    · exact mem.mp hx i
    · simp
  have hn (i) : (subBox S U x i).Nonempty := ⟨x i,mem.mp hp i⟩
  have ha (i) (a) (hh : a ∈ subBox S U x i) : a < b := by
    unfold subBox at hh
    split at hh
    · exact hlt i a hh
    · rw [mem_singleton.mp hh]; exact hlt i _ (mem.mp hx i)
  have h1 := Dp.steps (d := d) Conjectures.Goldbach.PcSingleStepFourierMoments hb
    (subBox S U x) Uᶜ (fun i hi => ⟨x i,ite_eq_right (mem_compl.mp hi)⟩)
    (fun i hi => by
      have hh : i ∈ U := by simpa using hi
      obtain ⟨s,m,hv,he⟩ := hl i hh
      exact ⟨s,m,hv,by simp [subBox,hh,he]⟩)
  have h2 := (flat_complex (pow_pos (by omega : 0 < b) h) hf).1
  have h3 := Dp.conclude hb (subBox S U x) Uᶜ hu ha hn h1 θ (fun u => (F u:ℂ))
    zero_lt_one hf.2 h2
  rw [Real.one_rpow,one_mul] at h3
  exact mass_l2 ⟨x,hp⟩ h3

theorem cut_fiber (U : Finset (Fin h)) {x} (hx : x ∈ grid S) :
    fiber (grid S) (frozen U) x = grid (subBox S U x) := by
  ext y
  rw [fiber,mem_filter,mem,mem,funext_iff]
  constructor
  · rintro ⟨hy,he⟩ i
    unfold subBox; split
    · exact hy i
    · next hi => simpa [frozen,hi] using he i
  · intro hy
    constructor
    · intro i
      specialize hy i
      unfold subBox at hy
      split at hy
      · exact hy
      · rw [mem_singleton.mp hy];exact mem.mp hx i
    · intro i
      specialize hy i
      by_cases hi : i ∈ U
      · simp [frozen,hi]
      · simpa [frozen,hi,subBox] using hy

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC PCDist
noncomputable section
namespace CheckDD

variable {h b d : ℕ} {F : ℕ → ℝ} {U : Finset (Fin h)} {S : Box h}

theorem patch_eq {x y} (hy : y ∈ fiber (grid S) (frozen U) x) (d : ℕ) :
    fiber (grid S) (narrow d U) y =
      fiber (fiber (grid S) (frozen U) x) (Dp.proj d) y := by
  obtain ⟨_,he⟩ := mem_filter.mp hy
  ext z
  simp only [fiber,mem_filter,← he,funext_iff]
  constructor
  · rintro ⟨hz,hh⟩
    refine ⟨⟨hz,fun i => ?_⟩,fun i => ?_⟩
    · by_cases hi : i ∈ U
      · simp [frozen,hi]
      · simpa [frozen,narrow,hi] using hh i
    · by_cases hi : i ∈ U
      · simpa [Dp.proj,narrow,hi] using hh i
      · have h : z i = y i := by simpa [narrow,hi] using hh i
        simp [Dp.proj,h]
  · rintro ⟨⟨hz,h1⟩,h2⟩
    refine ⟨hz,fun i => ?_⟩
    by_cases hi : i ∈ U
    · simpa [Dp.proj,narrow,hi] using h2 i
    · simpa [frozen,narrow,hi] using h1 i

theorem small (hb : 100 ≤ b) (hu : Uᶜ.card ≤ h/10000)
    (hlt : ∀ i, ∀ a ∈ S i, a < b) (hf : Flat (b^h) F)
    (hl : ∀ i ∈ U, ∃ s m, Dp.Valid b d m ∧ S i = Ico s (s+m)) :
    Small S d U (read b F) (gain b h) := by
  intro θ
  rw [mass_le_iff]
  refine partition_bound _ (frozen U) _ _ ?_
  intro x hx
  have hp : mass (fiber (grid S) (frozen U) x) (Dp.proj d) (phased (read b F) θ) ≤
      ((fiber (grid S) (frozen U) x).card:ℝ) * gain b h := by
    rw [cut_fiber U hx]
    exact parity_small hb hu hlt hf hl θ hx
  rw [mass_le_iff] at hp
  exact le_trans (le_of_eq (sum_congr rfl fun y hy => by rw [patch_eq hy d])) hp

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC Real
noncomputable section
namespace CheckDD

variable {b h r : ℕ}

theorem price (hb : 100 ≤ b) (hr : 15000 ≤ 2*r) (hr' : 2*r ≤ 20000) (h : ℕ) :
    (2:ℝ)^h * cost r b h (gain b h) ≤ exp (-(h:ℝ)) := by
  let X : ℝ := (↑(b^h:ℕ):ℝ)
  have hx : 1 ≤ X := by
    unfold X; exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ b) (n := h))
  have hn : 0 < X := by linarith
  have h1 : 2*(r*b)+1 ≤ b^4 := by
    have h2 : 100^3 ≤ b^3 := Nat.pow_le_pow_left hb 3
    rw [pow_succ]
    nlinarith only [hb,hr',Nat.mul_le_mul_right b h2,Nat.mul_le_mul_right b hr']
  have h2 : (((2*(r*b)+1)^h:ℕ):ℝ) ≤ X^(4:ℝ) := by
    rw [show (4:ℝ) = (↑(4:ℕ)) by norm_num,rpow_natCast]
    unfold X
    exact_mod_cast (Nat.pow_le_pow_left h1 h).trans_eq (by rw [← pow_mul,mul_comm,pow_mul])
  have h3 : (gain b h * gain b h)^r ≤ X^(-5:ℝ) := by
    unfold gain
    rw [← sq,← pow_mul,← rpow_mul_natCast (by positivity : 0 ≤ (↑(b^h:ℕ):ℝ))]
    apply rpow_le_rpow_of_exponent_le hx
    have hr : (15000:ℝ) ≤ ↑(2*r:ℕ) := by exact_mod_cast hr
    linarith
  have hc : cost r b h (gain b h) ≤ X⁻¹ := by
    refine (mul_le_mul h2 h3 (pow_nonneg (mul_self_nonneg _) _) (by positivity)).trans_eq ?_
    rw [← rpow_add hn,show (4:ℝ)+ -5 = -1 by norm_num,rpow_neg_one]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [exp_neg,show exp (h:ℝ) = exp 1 ^ h by rw [← exp_nat_mul,mul_one],← inv_pow]
  unfold X
  rw [Nat.cast_pow,← inv_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  linarith [Real.exp_one_lt_d9]

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC Real
noncomputable section
namespace CheckDD

theorem rate_ok {q : ℝ} (hq : 0 < q) (hq' : q < 1) {r : ℕ}
    (hr : 15000 ≤ 2*r) (hr' : 2*r ≤ 20000) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (b h : ℕ), 100 ≤ b → 40000 ≤ h →
      q^(h/20000) + 2^h * cost r b h (gain b h) ≤
        (((2*exp (-κ*h))^2)^r)^2 := by
  let c := min 1 (-log q / 40000)
  have hq1 : log q < 0 := log_neg hq hq'
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hr0 : 0 < r := by omega
  let κ := c / ((2*r*2:ℕ):ℝ)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,?_⟩
  intro b h hb hh
  have h1 : q^(h/20000) ≤ exp (-c*h) := by
    rw [← exp_log hq,← exp_nat_mul,exp_le_exp]
    have hi : (h:ℝ) ≤ 40000*↑(h/20000:ℕ) := by
      exact_mod_cast (show h ≤ 40000*(h/20000) by omega)
    have hu : c ≤ -log q / 40000 := min_le_right ..
    nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h),
      mul_le_mul_of_nonneg_right hi (neg_nonneg.mpr hq1.le)]
  have h2 := (price hb hr hr' h).trans (show exp (-(h:ℝ)) ≤ exp (-c*h) by
    rw [exp_le_exp]
    nlinarith [show c ≤ 1 from min_le_left ..])
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul,← pow_mul,← pow_mul,mul_pow,← exp_nat_mul]
  have he : ((2*r*2:ℕ):ℝ) * (-κ*h) = -c*h := by
    unfold κ
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ (by positivity : ((2*r*2:ℕ):ℝ) ≠ 0)]
  rw [← Nat.mul_assoc,he]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (exp_pos _).le

end CheckDD
end
end SphMS

namespace SphMS
open Finset PCDist SpherePC Real
noncomputable section
namespace CheckDD

variable {b d h K : ℕ} {s m x y : Fin h → ℕ} {V : Finset (Fin h)} {F : ℕ → ℝ}

def region (V : Finset (Fin h)) (x s m : Fin h → ℕ) : Box h :=
  fun i => if i ∈ V then {x i} else Ico (s i) (s i + m i)

theorem valid_digits (hb : 100 ≤ b) {n : ℕ} (hm : Fits b d n) :
    4 ≤ n ∧ Dp.Valid b d n := by
  rcases hm with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨by omega,Or.inl ⟨h1,hb,h2⟩⟩
  · refine ⟨?_,Or.inr ⟨h1,?_⟩⟩
    · rcases h2 with ⟨_,_⟩|⟨_,_,_,_,_⟩ <;> omega
    · rcases h2 with ⟨ho,hm⟩|h
      · exact Or.inl ⟨by obtain ⟨k,hk⟩ := ho;omega,ho,hm⟩
      · exact Or.inr h

theorem region_le (hx : ∀ i ∈ V, x i < b)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) (i) (v) (hv : v ∈ region V x s m i) :
    v < b := by
  unfold region at hv
  split at hv
  · next hi => rw [mem_singleton.mp hv];exact hx i hi
  · next hi => exact (mem_Ico.mp hv).2.trans_le (hm i hi).1

theorem region_nonempty (hb : 100 ≤ b) (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) :
    (grid (region V x s m)).Nonempty := by
  refine ⟨fun i => if i ∈ V then x i else s i,mem.mpr fun i => ?_⟩
  by_cases hi : i ∈ V
  · simp [region,hi]
  · have := (valid_digits hb (hm i hi).2).1
    simp only [region,hi,ite_false,mem_Ico]; omega

theorem region_small (hb : 100 ≤ b) (hx : ∀ i ∈ V, x i < b)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) (hf : Flat (b^h) F)
    {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/10000) (hs : U ⊆ Vᶜ) :
    Small (region V x s m) d U (read b F) (gain b h) := by
  refine small hb hu (region_le hx hm) hf ?_
  intro i hi
  have hi' := mem_compl.mp (hs hi)
  exact ⟨s i,m i,(valid_digits hb (hm i hi').2).2,ite_eq_right hi'⟩

theorem all_pins (V : Finset (Fin h)) (x y s m : Fin h → ℕ) :
    Pinned (region V x s m) (region V y s m) V := by
  intro i hi u hu v hv
  simp [region,hi] at hu hv
  exact hu.trans hv.symm

theorem all_gaps {r : ℕ} {hr : 2 ≤ r} {q} (hgap : CycleGap r hr q)
    (hb : 100 ≤ b) (hd : d = 1 ∨ d = 2)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) :
    Gaps r d (region V x s m) (region V y s m) V q := by
  intro i hi
  have hi' := mem_compl.mp hi
  simp only [rows,region,ite_eq_right hi']
  exact row_gap hgap hd (valid_digits hb (hm i hi').2).1 (s i)

end CheckDD
end
end SphMS

namespace SphMS
open Finset SpherePC Real PCDist
noncomputable section
namespace CheckDD

variable {b d h K : ℕ} {s m x y : Fin h → ℕ} {V : Finset (Fin h)} {F : ℕ → ℝ}

theorem use_region {r : ℕ} (hb : 100 ≤ b)
    (hx : ∀ i ∈ V, x i < b ∧ y i < b)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) (hf : Flat (b^h) F)
    {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/10000) (hs : U ⊆ Vᶜ) :
    Dual (region V x s m) (region V y s m) d r U
      (tens (read b F) (read b F)) (cost r b h (gain b h)) := by
  have h1 (i) (hi : i ∈ V) := (hx i hi).1
  have h2 (i) (hi : i ∈ V) := (hx i hi).2
  have h1' (z) (hz : z ∈ grid (region V x s m)) (i) := region_le h1 hm i _ (mem.mp hz i)
  have h2' (z) (hz : z ∈ grid (region V y s m)) (i) := region_le h2 hm i _ (mem.mp hz i)
  exact factor h1' h2' (fun z hz => hf.1 _ (value_lt _ _ (h1' z hz)))
    (fun z hz => hf.1 _ (value_lt _ _ (h2' z hz))) (by unfold gain; positivity)
    (region_small hb h1 hm hf hu hs) (region_small hb h2 hm hf hu hs)

theorem bounded {k : ℕ} {hr : 2 ≤ 2^(k+1)} {q A : ℝ} (hg : CycleGap (2^(k+1)) hr q)
    (hq : 0 < q) (hb : 100 ≤ b) (hd : d = 1 ∨ d = 2) (hp : 0 < A)
    (hc : q^(h/20000) + 2^h * cost (2^(k+1)) b h (gain b h) ≤ (((A^2)^(2^(k+1)))^2)) :
    DD b d h A := by
  intro V x y s m F hv hx hm hf t g hgn
  have h1 (i) (hi : i ∈ V) := (hx i hi).1
  have h2 (i) (hi : i ∈ V) := (hx i hi).2
  have h1' (z) (hz : z ∈ grid (region V x s m)) (i) := region_le h1 hm i _ (mem.mp hz i)
  have h2' (z) (hz : z ∈ grid (region V y s m)) (i) := region_le h2 hm i _ (mem.mp hz i)
  apply combine (k := k) (d := d) (f := read b F) (g := read b F) (all_pins V x y s m) hv
    (fun z hz => hf.1 _ (value_lt _ _ (h1' z hz)))
    (fun z hz => hf.1 _ (value_lt _ _ (h2' z hz)))
    (region_nonempty hb hm) (region_nonempty hb hm) hq.le hp
    (show 0 ≤ cost (2^(k+1)) b h (gain b h) by unfold cost gain; positivity)
    (all_gaps hg hb hd hm) (fun _ hu hs => use_region hb hx hm hf hu hs) hc g
  exact fun u h v h' e => hgn v h' u h e

theorem independent :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (b d K : ℕ), Cases b d K →
    ∃ C : ℝ, ∃ H : ℕ, 0 < C ∧ ∀ h ≥ H, DD b d h (C * exp (-κ * (h:ℝ))) := by
  have hr : 2 ≤ (2:ℕ)^(12+1) := by norm_num
  obtain ⟨q,hq,hq',hg⟩ := exists_gap _ hr
  obtain ⟨κ,hκ,hc⟩ := rate_ok (r := 2^(12+1)) hq hq' (by norm_num) (by norm_num)
  refine ⟨κ,hκ,?_⟩
  intro b d K hbase
  have hb := base_large hbase
  have hd : d = 1 ∨ d = 2 := by unfold Cases at hbase;omega
  refine ⟨2,40000,by norm_num,fun h hh => ?_⟩
  exact bounded (k := 12) hg hq hb hd (by positivity) (hc b h hb hh)

end CheckDD
end
end SphMS
