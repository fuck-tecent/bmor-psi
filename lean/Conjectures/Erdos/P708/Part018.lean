import Conjectures.Erdos.P708.Part017

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- StampCounts.lean
section
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Erdos708.FloorKernels Erdos708.ElementaryPi
open Erdos708.ProductClock.Recip Finset ArithmeticFunction
noncomputable section
theorem counts_of_window {γ : ℝ} (C : FloorCertificate Real.log γ)
    (J : SmallCounts Real.log) (log1000 : 65/10 ≤ Real.log 1000)
    (F : ∀ n : ℕ, 41 ≤ n → n ≤ 250000 → Window γ n) :
    Erdos708.Elementary.Counts Real.log (center γ) := by
  constructor
  · intro n hn
    rcases lt_or_ge n 41 with h|h
    · linarith only [J.tiny n hn (by omega),Nat.cast_nonneg (α:=ℝ) n]
    rw [pc_eq]
    rcases le_total n 250000 with hu|hu
    · exact (F _ h hu).2.1
    exact (large_upper C log1000 (fun m hm hm' ↦ (F m (by omega) hm').2.1)
      (by omega : 1000 ≤ n)).2
  · intro n hn
    rcases lt_or_ge n 41 with h|h
    · linarith only [J.low n hn (by omega),Nat.cast_nonneg (α:=ℝ) n]
    rw [pc_eq]
    rcases le_total n 250000 with hu|hu
    · exact (F _ h hu).2.2
    change 9/10*n ≤ budget n
    linarith only [(psi_band C hu).1,psi_le (by omega : 0 < n),Nat.cast_nonneg (α:=ℝ) n]
  · intro n hn
    rcases le_total n 250000 with hu|hu
    · exact (F _ hn hu).1
    have he := (mangoldt_floor C (X:=(n:ℝ)) (by exact_mod_cast hu)).1
    simp only [E,rows,Nat.floor_natCast] at he
    unfold center total
    linarith only [he]
  · exact @Erdos708.Elementary.weights Real.log (center γ) vonMangoldt γ
      (fun _ ↦ vonMangoldt_nonneg) (fun _ hp ↦ vonMangoldt_apply_prime hp) (fun _ _ ↦ rfl)
theorem center_eq (γ : ℝ) : center γ = ProductClock.Moment.Signed vonMangoldt γ := by
  funext n
  simp only [center,total,ProductClock.Moment.Signed,E,rows,Nat.floor_natCast]
theorem counts_of_trace {γ : ℝ} {rs : List Mark} {t : State}
    (C : FloorCertificate Real.log γ) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (H : run initial rs = (t,true)) (ht : t.size = 22191) (hf : covers t limit = true) :
    Erdos708.Elementary.Counts Real.log (ProductClock.Moment.Signed vonMangoldt γ) := by
  rw [←center_eq]
  refine counts_of_window C actual_log_facts.smallCounts (by linarith only [log1000_digits.1]) ?_
  intro n hn hu
  exact locate actual_log_enclosure hg initial_ok H hf
    (fun _ _ hb hp ↦ full H ht hb hp) hn (show 1 ≤ n by omega) hu
end
end Erdos708.Stamps
end

-- MomentJump.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
def Energy (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := Primitive a γ n + (Signed a γ n)^2/2
def Jump (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := a n / n * (Signed a γ n - (a n / n)/2)
def Leak (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  ∑ k ∈ (Ioc 250000 n).filter (fun k ↦ ¬k.Prime), Jump a γ k
theorem energy_form (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :
    Energy a γ n = ((∑ k ∈ Icc 1 n, a k/k) + γ)^2/2 -
      ∑ k ∈ Icc 1 n, a k/k * Real.log k := by
  unfold Energy Primitive Signed F E rows
  rw [Nat.floor_natCast]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  ring
theorem jump_energy (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :
    Energy a γ (n+1) - Energy a γ n = Jump a γ (n+1) := by
  rw [energy_form,energy_form]
  unfold Jump Signed E rows
  rw [Nat.floor_natCast]
  simp only [sum_Icc_succ_top (Nat.succ_pos n)]
  ring
theorem jump_leak (a : ℕ → ℝ) (γ : ℝ) {n : ℕ} (hn : 250000 ≤ n) :
    Leak a γ (n+1) - Leak a γ n =
      if (n+1).Prime then 0 else Jump a γ (n+1) := by
  unfold Leak
  rw [sum_filter,sum_filter,sum_Ioc_succ_top hn]
  by_cases hp : (n+1).Prime <;> simp [hp]
def trajectory (a : ℕ → ℝ) (γ : ℝ) (R : ℕ → ℝ) (n : ℕ) :=
  if n ≤ 250000 then R n else R 250000 + (Energy a γ n - Energy a γ 250000) - Leak a γ n
theorem trajectory_large (a : ℕ → ℝ) (γ : ℝ) (R : ℕ → ℝ) {n : ℕ}
    (hn : 250000 ≤ n) :
    trajectory a γ R n = R 250000 + (Energy a γ n - Energy a γ 250000) - Leak a γ n := by
  unfold trajectory
  split
  · rename_i h
    rw [le_antisymm h hn]
    simp [Leak]
  · rfl
theorem trajectory_next (a : ℕ → ℝ) (γ : ℝ) (R : ℕ → ℝ) {n : ℕ}
    (hn : 250000 ≤ n) :
    trajectory a γ R (n+1) = trajectory a γ R n +
      if (n+1).Prime then Jump a γ (n+1) else 0 := by
  rw [trajectory_large a γ R (hn.trans n.le_succ),trajectory_large a γ R hn]
  have h := jump_leak a γ hn
  by_cases hp : (n+1).Prime <;> simp [hp] at h ⊢ <;> linarith only [h,jump_energy a γ n]
end
end Erdos708.ProductClock.Moment
end

-- MomentEuler.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
structure EulerData (a : ℕ → ℝ) (κ γ : ℝ) : Prop where
  weights : Weights a
  positive : 0 < κ
  normalize : Real.log κ = -γ
  trunc : Truncation a
  exactA : ∀ n : ℕ, 250000 ≤ n →
    |Real.log n * (Cancel.A a n - Real.log (Real.log n) - γ) - Signed a γ n| ≤ 0.061/Real.log n
  small : ∀ n : ℕ, 250000 ≤ n → |Signed a γ n| ≤ 11/100
  bounded : ∀ n : ℕ, 250000 ≤ n →
    -292/1000 ≤ tail Real.log 250000 - Primitive a γ n ∧
      tail Real.log 250000 - Primitive a γ n ≤ -231/1000
namespace EulerData
variable {a : ℕ → ℝ} {κ γ : ℝ}
theorem endpoint {n : ℕ} (P : EulerData a κ γ) (hn : 250000 ≤ n) (hp : (n+1).Prime)
    (H : Edge (density (n+1)/κ) (density n/κ) (n+1:ℕ)) :
    High (density (n+1)/κ) (density n/κ) (n+1:ℕ) (Real.log (n+1:ℕ)) (Signed a γ (n+1)) := by
  have h0 : (250000:ℝ) < ↑(n+1:ℕ) := by exact_mod_cast (show 250000 < n+1 by omega)
  have hl := log_floor h0.le
  have hx : 0 < Real.log (n+1:ℕ) := by linarith only [hl]
  have hn' : 250000 ≤ n+1 := by omega
  have hs := P.small _ hn'
  obtain ⟨h1,h2⟩ := abs_le.mp (P.exactA _ hn')
  refine ⟨H,h0,hl,log_square h0.le,hs,?_,?_⟩
  · apply lower_offset hx (H.pos.trans_le H.order)
    rw [log_offset P.positive P.normalize _ hx]
    have he : Cancel.A a (n+1) = Cancel.A a n + 1/↑(n+1:ℕ) := by
      unfold Cancel.A
      rw [sum_Icc_succ_top (Nat.succ_pos n),weighted_prime P.weights hp]
      have hp' : 0 < (↑(n+1:ℕ):ℝ) := by positivity
      field_simp
    rw [he] at h1
    have h3 := mul_le_mul_of_nonneg_left (P.trunc n hn).1 hx.le
    rw [show Real.log (n+1:ℕ) / ↑(n+1:ℕ) =
      Real.log (n+1:ℕ) * (1/↑(n+1:ℕ)) by ring]
    linarith only [h1,h3]
  · apply upper_offset hl H.pos hs
    rw [log_offset P.positive P.normalize _ hx]
    have h3 := mul_le_mul_of_nonneg_left (P.trunc _ hn').2 hx.le
    rw [mul_div_cancel₀ _ hx.ne'] at h3
    linarith only [h2,h3]
end EulerData
end
end Erdos708.ProductClock.Moment
end

-- MomentRamp.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
structure RampData (a : ℕ → ℝ) (κ γ : ℝ) (R : ℕ → ℝ) : Prop where
  start : R 600 = 0
  top : density 600/κ ≤ 5/32
  composite : ∀ n : ℕ, 600 ≤ n → n < 250000 → ¬(n+1).Prime → R (n+1) = R n
  prime : ∀ n : ℕ, 600 ≤ n → n < 250000 → (n+1).Prime →
    R (n+1) = R n + (64/1000)/↑(n+1:ℕ)
  low : ∀ n : ℕ, 600 ≤ n → n < 250000 → (n+1).Prime →
    Real.log ↑(n+1:ℕ) ≤ 1/(density n/κ)
  high : ∀ n : ℕ, 600 ≤ n → n < 250000 → (n+1).Prime →
    1/(density (n+1)/κ) ≤ Real.log ↑(n+1:ℕ) + 6/100
  anchor : 41/1000 ≤ R 250000 ∧ R 250000 ≤ 43/1000
  drift : |Signed a γ 250000| ≤ 1/1000
  energy : -262/1000 ≤ tail Real.log 250000 - Primitive a γ 250000 ∧
    tail Real.log 250000 - Primitive a γ 250000 ≤ -259/1000
namespace RampData
variable {a R : ℕ → ℝ} {κ γ : ℝ}
theorem mono (D : RampData a κ γ R) {n m : ℕ}
    (hn : 600 ≤ n) (h : n ≤ m) (hm : m ≤ 250000) : R n ≤ R m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm' ih =>
    apply le_trans (ih (by omega))
    by_cases hp : (m+1).Prime
    · rw [D.prime _ (by omega) (by omega) hp]
      exact le_add_of_nonneg_right (by positivity)
    · rw [D.composite _ (by omega) (by omega) hp]
theorem edge (D : RampData a κ γ R) (hk : 0 < κ) {n : ℕ}
    (hn : 600 ≤ n) (hp : (n+1).Prime) : Edge (density (n+1)/κ) (density n/κ) (n+1:ℕ) := by
  have h : density n/κ ≤ 5/32 := by
    clear hp
    induction n, hn using Nat.le_induction with
    | base => exact D.top
    | succ n hn ih =>
      have h : density (n+1) ≤ density n := by
        rw [density]
        split
        · exact sub_le_self _ (div_nonneg (density_pos n).le (by positivity))
        · exact le_rfl
      exact (div_le_div_of_nonneg_right h hk.le).trans ih
  refine ⟨by exact_mod_cast (show 600 < n+1 by omega),?_,div_pos (density_pos _) hk,h⟩
  rw [density,ite_eq_left hp]
  ring
end RampData
end
end Erdos708.ProductClock.Moment
end

-- MomentPotential.lean
section
namespace Erdos708.ProductClock.PrimeTail
open Finset
noncomputable section
def potential (r : ℝ) := (Real.log r+2)/(2*r)
theorem drop {q : ℝ} (hq : 4 ≤ q) :
    Real.log q * (q/(q-1)/q^2) ≤ potential (q-2) - potential q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hq2 : 0 < q-2 := by linarith
  have hl := Real.log_nonneg (show 1 ≤ q by linarith)
  have hr := Real.log_le_sub_one_of_pos (div_pos hq0 hq2)
  rw [Real.log_div hq0.ne' hq2.ne'] at hr
  have h1 : (Real.log q - Real.log (q-2))*(q-2) ≤ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hr hq2.le
    rw [sub_mul (q/(q-2)),div_mul_cancel₀ _ hq2.ne'] at h2
    linarith
  calc
    _ = Real.log q / (q*(q-1)) := by field_simp
    _ ≤ Real.log q / (q*(q-2)) :=
      div_le_div_of_nonneg_left hl (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
    _ ≤ _ := by
      unfold potential
      field_simp
      have h3 : (Real.log q - Real.log (q-2))*q ≤ 4 := by
        apply (le_div_iff₀ hq0).mp
        exact ((le_div_iff₀ hq2).mpr h1).trans
          ((div_le_div_iff₀ hq2 hq0).mpr (by linarith))
      linarith only [h3]
def tail (j : ℕ) := -potential (2*j-1)
theorem cap500 : Real.log 500 ≤ 65/10 := by
  have h := Erdos708.FloorKernels.cap_real
  rw [show (250000:ℝ) = 500*500 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h
  linarith
theorem sum_drop {m : ℕ} (hm : 250 ≤ m) :
    ∑ j ∈ Ico 250 m, (tail (j+1)-tail j) ≤ 85/9980 := by
  rw [sum_Ico_sub _ hm]
  have hm' : 250 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh : tail m ≤ 0 := by
    have hl := Real.log_nonneg (show 1 ≤ 2*(m:ℝ)-1 by linarith)
    exact neg_nonpos.mpr (div_nonneg (by linarith) (by linarith))
  have h2 : -(85/9980) ≤ tail 250 := by
    unfold tail potential
    norm_num
    linarith only [cap500,Real.log_le_log (by norm_num : (0:ℝ) < 499) (by norm_num : (499:ℝ) ≤ 500)]
  linarith
end
end Erdos708.ProductClock.PrimeTail
end

-- MomentGeometric.lean
section
namespace Erdos708.ProductClock.PrimeTail
open Finset
noncomputable section
theorem sparse (s : Finset ℕ) {p : ℕ} (hp : 2 ≤ p)
    (hs : ∀ n ∈ s, ∃ k : ℕ, n = p^k)
    (H : ℝ) (hH : 0 < H) (hh : ∀ n ∈ s, H ≤ n) :
    ∑ n ∈ s, (1:ℝ)/n ≤ p/(p-1:ℝ)/H := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  induction s using Finset.strongInductionOn generalizing H with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty]
      positivity
    let m := s.min' hne
    have hm : m ∈ s := min'_mem _ _
    obtain ⟨k,hk⟩ := hs m hm
    have hnext : ∀ n ∈ s.erase m, H*p ≤ (n:ℝ) := by
      intro n hn
      obtain ⟨hnm,hn'⟩ := mem_erase.mp hn
      have hl : m < n := lt_of_le_of_ne (min'_le _ _ hn') (Ne.symm hnm)
      obtain ⟨r,hr⟩ := hs n hn'
      have hkr : k+1 ≤ r := by
        by_contra! h
        rw [hk,hr] at hl
        exact hl.not_ge (Nat.pow_le_pow_right (by omega) (by omega))
      have hmn : m*p ≤ n := by rw [hk,hr,← pow_succ];exact Nat.pow_le_pow_right (by omega) hkr
      exact (mul_le_mul_of_nonneg_right (hh m hm) hp0.le).trans (by exact_mod_cast hmn)
    rw [←add_sum_erase _ _ hm]
    refine (add_le_add (one_div_le_one_div_of_le hH (hh _ hm))
      (ih _ (erase_ssubset hm) (fun n hn ↦ hs n (mem_erase.mp hn).2)
        _ (mul_pos hH hp0) hnext)).trans ?_
    apply le_of_eq
    field_simp
    ring
def bucket (n : ℕ) := if n.minFac = 2 then 0 else n.minFac/2
def base (j : ℕ) := if j = 0 then 2 else 2*j+1
theorem base_ok {n j : ℕ} (hn : 250000 < n) (hj : bucket n = j) :
    n.minFac = base j := by
  have h := Nat.minFac_prime (by omega : n ≠ 1)
  have hh := h.two_le
  unfold bucket at hj
  unfold base
  rcases h.eq_two_or_odd with h'|h' <;> split_ifs at * <;> omega
theorem power {n j : ℕ} (hn : 250000 < n) (hj : bucket n = j)
    (ha : IsPrimePow n) (hb : ¬n.Prime) : ∃ k : ℕ, 2 ≤ k ∧ n = base j ^ k := by
  have he := base_ok hn hj
  obtain ⟨p,k,hp,hk,h⟩ := (isPrimePow_nat_iff n).mp ha
  rw [← h,hp.pow_minFac hk.ne'] at he
  refine ⟨k,?_,by rw [← he,h]⟩
  by_contra! hlt
  have h1 : k=1 := by omega
  rw [h1,pow_one] at h
  exact hb (h ▸ hp)
theorem fiber {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log n.minFac else 0)
    {s : Finset ℕ} {j : ℕ}
    (hs : ∀ n ∈ s, 250000 < n ∧ ¬n.Prime ∧ bucket n = j)
    {H : ℝ} (hH : 0 < H)
    (hh : ∀ n ∈ s, IsPrimePow n → H ≤ n) :
    ∑ n ∈ s, a n / n ≤ Real.log (base j) * (base j/(base j-1:ℝ)/H) := by
  have hp : 2 ≤ base j := by unfold base;split <;> omega
  have hl : 0 ≤ Real.log (base j) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ base j by omega))
  let u := s.filter IsPrimePow
  have hsub (n : ℕ) (hn : n ∈ u) : ∃ k : ℕ, n = base j ^ k := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4,h5⟩ := hs n h1
    obtain ⟨k,_,hk⟩ := power h3 h5 h2 h4
    exact ⟨k,hk⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse u hp hsub H hH
    (fun n hn ↦ hh n (mem_filter.mp hn).1 (mem_filter.mp hn).2)) hl)
  rw [mul_sum,show u = s.filter IsPrimePow from rfl,sum_filter]
  apply sum_le_sum
  intro n hn
  obtain ⟨h1,_,h2⟩ := hs n hn
  rw [ha,base_ok h1 h2]
  split <;> simp [div_eq_mul_inv]
end
end Erdos708.ProductClock.PrimeTail
end

-- MomentMass.lean
section
namespace Erdos708.ProductClock.PrimeTail
open Finset
noncomputable section
variable {a : ℕ → ℝ}
  (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log n.minFac else 0)
include ha
theorem small_bucket {s : Finset ℕ} {j : ℕ}
    (hs : ∀ n ∈ s, 250000 < n ∧ ¬n.Prime ∧ bucket n = j) (hj : j < 250)
    {c : ℝ} (hcap : (base j : ℝ) ≤ c*(base j-1:ℝ)) :
    ∑ n ∈ s, a n/n ≤ 65/10*(c/250000) := by
  have hp : 2 ≤ base j ∧ base j ≤ 500 := by unfold base; split <;> omega
  have hp1 : (2:ℝ) ≤ base j := by exact_mod_cast hp.1
  have hh := Real.log_le_log (show 0 < (base j:ℝ) by linarith)
    (show (base j:ℝ) ≤ 500 by exact_mod_cast hp.2)
  have hpos : 0 < (base j:ℝ)-1 := by linarith
  refine (fiber ha hs (by norm_num : (0:ℝ)<250000)
    (fun n hn _ ↦ by exact_mod_cast (hs n hn).1.le)).trans ?_
  exact mul_le_mul (hh.trans cap500) (div_le_div_of_nonneg_right
    ((div_le_iff₀ hpos).mpr hcap) (by norm_num)) (by positivity) (by norm_num)
theorem big_bucket {s : Finset ℕ} {j : ℕ}
    (hs : ∀ n ∈ s, 250000 < n ∧ ¬n.Prime ∧ bucket n = j) (hj : 250 ≤ j) :
    ∑ n ∈ s, a n/n ≤ tail (j+1)-tail j := by
  have hb : base j = 2*j+1 := ite_eq_right (by omega)
  have hp : (4:ℝ) ≤ base j := by exact_mod_cast (show 4 ≤ base j by omega)
  have hpos : 0 < (base j:ℝ) := by linarith
  refine (fiber ha hs (show 0 < (base j:ℝ)^2 by positivity) ?_).trans ?_
  · intro n hn h
    obtain ⟨h1,h2,h3⟩ := hs n hn
    obtain ⟨k,hk,hkn⟩ := power h1 h3 h h2
    rw [hkn]
    exact_mod_cast Nat.pow_le_pow_right (show 0 < base j by omega) hk
  · refine (drop hp).trans ?_
    unfold tail
    rw [hb]
    push_cast
    rw [show 2*(j:ℝ)+1-2=2*j-1 by ring,show 2*((j:ℝ)+1)-1=2*j+1 by ring]
    exact le_of_eq (by ring)
theorem nonprime_mass (M : ℕ) :
    ∑ n ∈ (Ioc 250000 M).filter (fun n ↦ ¬n.Prime), a n/n ≤ 16/1000 := by
  let s := (Ioc 250000 M).filter (fun n ↦ ¬n.Prime)
  let m := M+250
  let F := fun j ↦ ∑ n ∈ s.filter (fun n ↦ bucket n = j), a n/n
  have hs (j : ℕ) : ∀ n ∈ s.filter (fun n ↦ bucket n = j),
      250000 < n ∧ ¬n.Prime ∧ bucket n = j := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact ⟨(mem_Ioc.mp h3).1,h4,h2⟩
  have hm : 250 ≤ m := by unfold m;omega
  have he : ∀ n ∈ s, bucket n ∈ Ico 0 m := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have h3 := Nat.minFac_le (show 0<n by omega)
    rw [mem_Ico]
    unfold bucket m
    split <;> omega
  have h1 : ∑ j ∈ Ico 0 5, F j ≤ 5 * (65/10*(2/250000)) := by
    calc
      _ ≤ ∑ _j ∈ Ico 0 5, (65/10*((2:ℝ)/250000)) := by
        apply sum_le_sum
        intro j hj
        apply small_bucket ha (hs j) (by obtain ⟨_,h⟩ := mem_Ico.mp hj;omega)
        have h2 : (2:ℝ) ≤ base j := by
          exact_mod_cast (show 2 ≤ base j by unfold base;split <;> omega)
        linarith
      _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul];norm_num
  have h2 : ∑ j ∈ Ico 5 250, F j ≤ 245 * (65/10*(11/10/250000)) := by
    calc
      _ ≤ ∑ _j ∈ Ico 5 250, (65/10*((11:ℝ)/10/250000)) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h3,h4⟩ := mem_Ico.mp hj
        apply small_bucket ha (hs j) h4
        have h5 : (11:ℝ) ≤ base j := by
          exact_mod_cast (show 11 ≤ base j by unfold base;split <;> omega)
        linarith
      _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul];norm_num
  have h3 : ∑ j ∈ Ico 250 m, F j ≤ 85/9980 :=
    (sum_le_sum (fun j hj ↦ big_bucket ha (hs j) (mem_Ico.mp hj).1)).trans (sum_drop hm)
  rw [← sum_fiberwise_of_maps_to he]
  change ∑ j ∈ Ico 0 m, F j ≤ _
  rw [← sum_Ico_consecutive F (by decide : 0 ≤ 250) hm,
    ← sum_Ico_consecutive F (by decide : 0 ≤ 5) (by decide : 5 ≤ 250)]
  linarith only [h1,h2,h3]
end
end Erdos708.ProductClock.PrimeTail
end

-- MomentBounds.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
variable {a R : ℕ → ℝ} {κ γ : ℝ}
theorem EulerData.leak (P : EulerData a κ γ) (n : ℕ) :
    |Leak a γ n| ≤ 2/1000 := by
  have h0 (m : ℕ) : 0 ≤ a m/m := by
    apply div_nonneg _ (by positivity)
    rw [P.weights]
    split
    · exact Real.log_nonneg (by exact_mod_cast Nat.minFac_pos m)
    · exact le_rfl
  let s := (Ioc 250000 n).filter (fun k ↦ ¬k.Prime)
  have h1 : ∑ k ∈ s, a k/k ≤ 16/1000 := PrimeTail.nonprime_mass P.weights n
  have h2 (k : ℕ) (hk : k ∈ s) : |Jump a γ k| ≤ 12/100 * (a k/k) := by
    have hu := (single_le_sum (f := fun k : ℕ ↦ a k/k) (fun k _ ↦ h0 k) hk).trans h1
    have hm := (mem_Ioc.mp (mem_filter.mp hk).1).1
    obtain ⟨h3,h4⟩ := abs_le.mp (P.small k hm.le)
    unfold Jump
    rw [abs_mul,abs_of_nonneg (h0 k),mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [h0 k],by linarith [h0 k]⟩) (h0 k)
  have h3 := (abs_sum_le_sum_abs (Jump a γ) s).trans (sum_le_sum h2)
  rw [←mul_sum] at h3
  exact h3.trans (by linarith only [h1])
theorem EulerData.running (P : EulerData a κ γ) (D : RampData a κ γ R)
    {n : ℕ} (hn : 250000 ≤ n) :
    0 ≤ trajectory a γ R n ∧ trajectory a γ R n ≤ 9/100 := by
  rw [trajectory_large a γ R hn]
  unfold Energy
  obtain ⟨h1,h2⟩ := P.bounded n hn
  obtain ⟨h3,h4⟩ := D.energy
  obtain ⟨h5,h6⟩ := D.anchor
  obtain ⟨h7,h8⟩ := abs_le.mp (P.leak n)
  have h9 : (Signed a γ n)^2 ≤ (11/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (P.small _ hn) _
  have h10 : (Signed a γ 250000)^2 ≤ (1/1000:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) D.drift _
  constructor
  · linarith only [h2,h3,h5,h8,h10,sq_nonneg (Signed a γ n)]
  · linarith only [h1,h4,h6,h7,h9,sq_nonneg (Signed a γ 250000)]
end
end Erdos708.ProductClock.Moment
end

-- MomentChain.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
structure CorrectBound (g f L : ℝ → ℝ) (K z : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  lower : ∀ r T : ℝ, 0 < T → 2 ≤ phase (L T) z → E r T ≤ bound g f false K (L T) z
  upper : ∀ r T : ℝ, 0 < T → 19/20 ≤ phase (L T) z → -E r T ≤ bound g f true K (L T) z
namespace CorrectBound
variable {g f L : ℝ → ℝ} {K K' a b x p κ : ℝ} {E F : ℝ → ℝ → ℝ}
theorem phase_mono (C : ClockArgs a b p x a) {w : ℝ} (hw : 0 < phase w a) :
    phase w a ≤ phase w b := by
  have hpos := C.pos
  have hb := C.hz.2
  unfold phase at *
  exact mul_le_mul hb (by linarith) (pos_of_mul_pos_right hw hpos.le).le
    (hpos.trans_le hb).le
theorem extend (B : CorrectBound g f L K b E) (C : ClockArgs a b p x a)
    (D : transfer g f K K' a b p x)
    (cap : ∀ r T : ℝ, 0 < T → E r T ≤ b*g 2)
    (next : ∀ r T : ℝ, 0 < T → F r T = E r T + (-E (r/p) (T/p))/p)
    (log_step : ∀ T : ℝ, 0 < T → L (T/p) = L T - x) :
    CorrectBound g f L K' a F := by
  have hp : 0 < p := by linarith [C.large]
  constructor
  · intro r T hT ht
    have h₁ := B.lower r T hT (ht.trans (phase_mono C (by linarith)))
    have hc : 19/20 ≤ phase (L (T/p)) b := by
      rw [log_step T hT]
      have hh := (C.compare (L T) ((by norm_num : (19:ℝ)/20 ≤ 2).trans ht)).lower
      unfold phase at *
      linarith only [hh,ht]
    have h₂ := B.upper (r/p) (T/p) (div_pos hT hp) hc
    rw [log_step T hT] at h₂
    rw [next _ _ hT]
    apply le_trans _ (D false _ ht)
    exact add_le_add h₁ (div_le_div_of_nonneg_right
      (by simpa only [Bool.not_false,slot,Bool.not_true,Bool.false_eq_true,false_and,ite_false] using h₂) hp.le)
  · intro r T hT ht
    have h₁ := B.upper r T hT (ht.trans (phase_mono C (by linarith)))
    have h₂ : E (r/p) (T/p) ≤ slot g f false K (L T-x) b := by
      rw [←log_step T hT]
      unfold slot
      split
      · exact cap _ _ (div_pos hT hp)
      · rename_i hn
        exact B.lower _ _ (div_pos hT hp) (le_of_not_gt (fun h ↦ hn ⟨rfl,h⟩))
    rw [next _ _ hT,neg_add,←neg_div,neg_neg]
    exact (add_le_add h₁ (div_le_div_of_nonneg_right h₂ hp.le)).trans (D true _ ht)
theorem chain {n₀ : ℕ} {z K : ℕ → ℝ} {err : ℕ → ℝ → ℝ → ℝ}
    (base : CorrectBound g f L (K n₀) (z n₀) (err n₀))
    (cap : ∀ n ≥ n₀, ∀ r T : ℝ, 0 < T → err n r T ≤ z n*g 2)
    (rel : ∀ n ≥ n₀,
      (z (n+1) = z n ∧ K (n+1) = K n ∧ err (n+1) = err n) ∨
      ∃ x p : ℝ, ClockArgs (z (n+1)) (z n) p x (z (n+1)) ∧
        transfer g f (K n) (K (n+1)) (z (n+1)) (z n) p x ∧
        (∀ r T : ℝ, 0 < T → err (n+1) r T =
          err n r T + (-err n (r/p) (T/p))/p) ∧
        (∀ T : ℝ, 0 < T → L (T/p) = L T - x))
    {N : ℕ} (hn : n₀ ≤ N) : CorrectBound g f L (K N) (z N) (err N) := by
  induction N, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    rcases rel n h with ⟨hz,hk,he⟩ | ⟨x,p,hp,htr,he,hl⟩
    · rw [hz,hk,he]
      exact ih
    · exact ih.extend hp htr (cap n h) he hl
theorem sieve {K : ℕ → ℝ} {log : ℝ → ℝ}
    (hk : 0 < κ) (hg : g 2 = κ)
    (base : CorrectBound g f L (K 600) (density 600/κ) (error (density 600) 600))
    (composite : ∀ n : ℕ, 600 ≤ n → ¬(n+1).Prime → K (n+1) = K n)
    (primes : ∀ n : ℕ, 600 ≤ n → (n+1).Prime →
      ClockArgs (density (n+1)/κ) (density n/κ) (n+1:ℕ) (log (n+1:ℕ)) (density (n+1)/κ) ∧
      transfer g f (K n) (K (n+1)) (density (n+1)/κ) (density n/κ) (n+1:ℕ) (log (n+1:ℕ)))
    (log_step : ∀ p : ℕ, 600 < p → p.Prime → ∀ T : ℝ, 0 < T →
      L (T/p) = L T - log p)
    {N : ℕ} (hn : 600 ≤ N) :
    CorrectBound g f L (K N) (density N/κ) (error (density N) N) := by
  refine chain (z := fun n ↦ density n / κ) (err := fun n ↦ error (density n) n) (K := K)
    base ?_ ?_ hn
  · intro n _ r T hT
    rw [hg,div_mul_cancel₀ _ hk.ne']
    exact error_le _ _ _ _ hT
  intro n h
  by_cases hp : (n+1).Prime
  · right
    obtain ⟨hc,ht⟩ := primes n h hp
    refine ⟨_,_,hc,ht,?_, log_step _ (by omega) hp⟩
    intro r T hT
    rw [density,ite_eq_left hp]
    exact error_step hp _ _ _ hT
  left
  rw [density,ite_eq_right hp]
  refine ⟨rfl,composite _ h hp,?_⟩
  funext r T
  exact error_not_prime hp _ _ _
end CorrectBound
end
end Erdos708.ProductClock.Moment
end

-- MomentTerminal.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
namespace Endpoint
variable {a x e w K t κ : ℝ} {g f : ℝ → ℝ}
theorem fee (H : Endpoint a x e) (P : Terminal g f correction κ)
    (ht : 2 ≤ t) : t*correction t*a^2 ≤ 30/100*(1/x)^2 := by
  have hh : t*correction t ≤ 28/100 := by
    rcases le_total 3 t with h|h
    · exact (P.long t h).2
    · linarith only [h,mul_le_mul_of_nonneg_left (P.hcap t).2 (show 0 ≤ t by linarith)]
  have hx : 0 < x := by linarith only [H.large]
  have ha : a ≤ (1025/1000)*(1/x) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ hx]
    exact H.weight.2
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg a)).trans ?_
  have hh' := pow_le_pow_left₀ H.pos.le ha 2
  linarith only [hh',sq_nonneg (1/x)]
theorem short_normal (H : Endpoint a x e) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    26/10*(polyHalf z+(11/100-e)/x) ≤
      89/100*(294/100*polyHalf z +14/10*extra x e -30/100*(1/x)^2) := by
  have hp : 0 ≤ polyHalf z := by
    unfold polyHalf
    nlinarith only [hz,mul_le_mul_of_nonneg_left hu hz]
  have hx : 0 < x := by linarith only [H.large]
  have hd : 1/x ≤ 1/6 := (div_le_iff₀ hx).mpr (by linarith only [H.large])
  have hh : 26/10*((11/100-e)/x) ≤ 89/100*(14/10*extra x e -30/100*(1/x)^2) := by
    unfold extra
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc,div_mul_cancel₀ _ hx.ne',mul_assoc,sub_mul,mul_assoc,
      div_mul_cancel₀ _ hx.ne',mul_assoc, sq (1/x),mul_assoc (1/x),div_mul_cancel₀ _ hx.ne']
    linarith only [hd,(abs_le.mp H.err).1]
  linarith only [hh,hp]
theorem upper_bound (H : Endpoint a x e) (D : Delay g f) (hk : 0 ≤ K)
    {i : Bool} (ht : leftEnd (!i) ≤ phase w a - 1) :
    bound g f i K w a ≤ a*level g f i (phase w a)+a^3*correction (phase w a) := by
  unfold bound
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg hk (D.slope_pos ht).le)) (pow_nonneg H.pos.le _)) _
theorem time_short (H : Endpoint a x e) (hw : 2*x ≤ w) (hu : w ≤ 3*x) :
    2 ≤ phase (w+1/2) a ∧ w/x+extra x e ≤ phase (w+1/2) a := by
  have hx : 0 < x := by linarith only [H.large]
  have hl := (le_div_iff₀ hx).mpr hw
  have h := H.shift hl ((div_le_iff₀ hx).mpr hu)
  rw [div_mul_cancel₀ _ hx.ne'] at h
  exact ⟨(hl.trans (le_add_of_nonneg_right H.extra_range.1)).trans h,h⟩
theorem short_gain (H : Endpoint a x e) (D : Delay g f)
    (P : Terminal g f correction κ) (hk : 0 ≤ K) (hw : 2*x ≤ w) (hu : w ≤ 3*x) :
    26/10*(polyHalf (w/x-2)+(11/100-e)/x) ≤
      w*(a*κ-bound g f false K (w+1/2) a) := by
  let t := phase (w+1/2) a
  have hx : 0 < x := by linarith only [H.large]
  have hw' : 0 < w := by linarith
  have hz := sub_nonneg.mpr ((le_div_iff₀ hx).mpr hw)
  have hz' : w/x-2 ≤ 1 := by linarith only [(div_le_iff₀ hx).mpr hu]
  obtain ⟨ht,hh⟩ := H.time_short hw hu
  have hs := P.short t _ _ hz hz' H.extra_range.1 H.extra_range.2 (by dsimp [t];linarith only [hh])
  have hm : bound g f false K (w+1/2) a ≤ a*g t+a^3*correction t :=
    H.upper_bound D hk (i:=false) (by change (19:ℝ)/20 ≤ phase _ _ -1;linarith only [ht])
  let R := a*κ-bound g f false K (w+1/2) a
  have hr : 294/100*polyHalf (w/x-2)+14/10*extra x e-30/100*(1/x)^2 ≤
      (w+1/2+6*a)*R := by
    have hu' := mul_le_mul_of_nonneg_left hm (show 0 ≤ w+1/2+6*a by linarith only [H.pos,hw'])
    have hid : (w+1/2+6*a)*(a*κ-(a*g t+a^3*correction t)) =
        t*(κ-g t)-t*correction t*a^2 := by unfold t phase;ring
    have hc : t*correction t*a^2 ≤ 30/100*(1/x)^2 := H.fee P ht
    unfold polyHalf R
    linarith only [hu',hid,hc,hs]
  have hp : 0 ≤ polyHalf (w/x-2) := by
    unfold polyHalf
    nlinarith only [hz,mul_le_mul_of_nonneg_left hz' hz]
  have hcost := H.short_normal hz hz'
  have hpos : 0 ≤ 26/10*(polyHalf (w/x-2)+(11/100-e)/x) :=
    mul_nonneg (by norm_num) (add_nonneg hp (div_nonneg (sub_nonneg.mpr (abs_le.mp H.err).2) hx.le))
  have htot := hcost.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  rw [←mul_assoc] at htot
  have hp' : 0 ≤ R := nonneg_of_mul_nonneg_right (hpos.trans htot)
    (by have := H.pos; positivity)
  exact htot.trans (mul_le_mul_of_nonneg_right (H.ratio hw) hp')
theorem long_gap (H : Endpoint a x e) (D : Delay g f)
    (P : Terminal g f correction κ) (hk : 0 ≤ K) (hw : 3*x ≤ w) :
    w*(bound g f false K (w+1/2) a+bound g f true K (w+1/2) a) ≤ 63/100 := by
  let t := phase (w+1/2) a
  have ht : 3 ≤ t := H.long_time hw
  have hw' : 0 < w := by linarith only [hw,H.large]
  have hm : bound g f false K (w+1/2) a ≤ a*g t+a^3*correction t :=
    H.upper_bound D hk (i:=false) (by change (19:ℝ)/20 ≤ t-1;linarith)
  have hu : bound g f true K (w+1/2) a ≤ a*f t+a^3*correction t :=
    H.upper_bound D hk (i:=true) (by change 2 ≤ t-1;linarith)
  let S := (a*g t+a^3*correction t)+(a*f t+a^3*correction t)
  have hs : 0 ≤ S := by
    have ha := H.pos
    have hg := D.lower_pos t
    have hf := D.upper_pos t (by linarith)
    have hc := (P.hcap t).1
    unfold S
    positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add hm hu) hw'.le).trans
    ((mul_le_mul_of_nonneg_right (show w ≤ w+1/2+6*a by linarith only [H.pos]) hs).trans ?_)
  have hid : (w+1/2+6*a)*S = t*(g t+f t)+2*(t*correction t)*a^2 := by
    unfold S t phase
    ring
  rw [hid]
  obtain ⟨h₁,h₂⟩ := P.long t ht
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),pow_le_pow_left₀ H.pos.le H.high 2]
end Endpoint
end
end Erdos708.ProductClock.Moment
end

-- MomentCompare.lean
section
namespace Erdos708.ProductClock.Moment.CorrectBound
theorem compare {g f L : ℝ → ℝ} {a e x K N w κ z target source need : ℝ}
    {E : ℝ → ℝ → ℝ}
    (B : CorrectBound g f L K a E) (D : Delay g f) (P : Terminal g f correction κ)
    (r : Endpoint a x e) (hk : 0 ≤ K)
    (hN : 0 < N) (hw : 2*x ≤ w) (hL : L N = w+1/2)
    (ht : E z N = a*κ-target/N) (hu : E 1 N = a*κ-source/N)
    (hshort : w ≤ 3*x → w*(need/N) ≤ 26/10*(polyHalf (w/x-2)+(11/100-e)/x))
    (hlong : 3*x ≤ w → 63/100 ≤ w*((source-need)/N)) :
    need ≤ target := by
  have hw0 : 0 < w := by linarith [r.large]
  have htime : 2 ≤ phase (L N) a := by
    rw [hL]
    rcases le_total w (3*x) with hu|hu
    · exact (r.time_short hw hu).1
    · linarith only [r.long_time hu]
  have low := B.lower z N hN htime
  rw [ht,hL] at low
  have aux : w*(need/N) ≤ w*(target/N) := by
    rcases le_total w (3*x) with h1 | h1
    · have hp := r.short_gain D P hk hw h1
      have h2 := mul_le_mul_of_nonneg_left low hw0.le
      linarith only [hshort h1,hp,h2]
    · have hact : 19/20 ≤ phase (L N) a := by
        rw [hL]
        linarith only [r.long_time h1]
      have up := B.upper 1 N hN hact
      rw [hu,hL] at up
      have h2 := r.long_gap D P hk h1
      have h3 := hlong h1
      rw [sub_div] at h3
      linarith only [h2,h3,mul_le_mul_of_nonneg_left low hw0.le,
        mul_le_mul_of_nonneg_left up hw0.le]
  exact (div_le_div_iff_of_pos_right hN).mp (le_of_mul_le_mul_left aux hw0)
end Erdos708.ProductClock.Moment.CorrectBound
end

-- ClockOdd.lean
section
namespace Erdos708.ProductClock
open Finset
open scoped Classical
noncomputable section
theorem count_two (t T : ℝ) :
    count 2 t T = (Ico ⌈(t-1)/2⌉ ⌈(t+T-1)/2⌉).card := by
  symm
  apply card_bij (fun x _ ↦ 2*x+1)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    have hl := Int.ceil_le.mp h₁
    have hu := Int.lt_ceil.mp h₂
    change 2*x+1 ∈ sift 2 t T
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.ceil_le.mpr ?_,Int.lt_ceil.mpr ?_⟩,?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    intro q hq ht
    have he : q = 2 := le_antisymm ht hq.two_le
    subst q
    omega
  · intro x _ y _ he
    change 2*x+1 = 2*y+1 at he
    omega
  · intro y hy
    obtain ⟨hm,hn⟩ := mem_filter.mp hy
    have hn' := hn 2 Nat.prime_two le_rfl
    obtain ⟨x,rfl⟩ : ∃ x : ℤ, y = 2*x+1 := ⟨y/2,by omega⟩
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
    have hl := Int.ceil_le.mp h₁
    have hu := Int.lt_ceil.mp h₂
    push_cast at hl hu
    exact ⟨x,mem_Ico.mpr ⟨Int.ceil_le.mpr (by linarith),Int.lt_ceil.mpr (by linarith)⟩,rfl⟩
theorem density_two : density 2 = 1/2 := by
  norm_num [density,Nat.not_prime_one,Nat.prime_two]
theorem initial_error (t T : ℝ) (hT : 0 < T) :
    error (density 2) 2 t T ≤ 1/T ∧ -error (density 2) 2 t T ≤ 1/T := by
  have hle := Int.ceil_mono (show (t-1)/2 ≤ (t+T-1)/2 by linarith)
  have hcast : (count 2 t T:ℝ) = (⌈(t+T-1)/2⌉:ℝ) - (⌈(t-1)/2⌉:ℝ) := by
    rw [count_two,Int.card_Ico,←Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg
      (sub_nonneg.mpr hle),Int.cast_sub]
  obtain ⟨ha,hb⟩ := Int.ceil_eq_iff.mp (rfl : ⌈(t-1)/2⌉ = ⌈(t-1)/2⌉)
  obtain ⟨hc,hd⟩ := Int.ceil_eq_iff.mp (rfl : ⌈(t+T-1)/2⌉ = ⌈(t+T-1)/2⌉)
  unfold error
  rw [hcast,density_two]
  constructor <;> field_simp <;> linarith
end
end Erdos708.ProductClock
end

-- ClockEnvelope.lean
section
namespace Erdos708.ProductClock
open Finset
open scoped Classical
noncomputable section
structure Envelope (L : ℝ → ℝ) (m k p : ℕ) (f u : ℕ → ℝ) (F U : ℝ) : Prop where
  cells : ∀ j ≤ k, ∀ t T : ℝ, 0 < T → (j:ℝ) ≤ m*L T →
    error (density p) p t T ≤ f j ∧ -error (density p) p t T ≤ u j
  tail : ∀ t T : ℝ, 0 < T → (k:ℝ) ≤ m*L T →
    error (density p) p t T * (m*L T/k)^8 ≤ F ∧
    -error (density p) p t T * (m*L T/k)^8 ≤ U
variable {L : ℝ → ℝ} {m k p s : ℕ} {f u f' u' : ℕ → ℝ} {F U F' U' : ℝ}
theorem Envelope.start
    (init : ∀ j ≤ k, ∀ T : ℝ, 0 < T → (j:ℝ) ≤ m*L T → 1/T ≤ f j ∧ 1/T ≤ u j)
    (tail : ∀ T : ℝ, 0 < T → (k:ℝ) ≤ m*L T →
      1/T * (m*L T/k)^8 ≤ F ∧ 1/T * (m*L T/k)^8 ≤ U) :
    Envelope L m k 2 f u F U := by
  constructor
  · intro j hj t T hT hw
    obtain ⟨a,b⟩ := initial_error t T hT
    obtain ⟨c,d⟩ := init j hj T hT hw
    exact ⟨a.trans c,b.trans d⟩
  · intro t T hT hw
    obtain ⟨a,b⟩ := initial_error t T hT
    obtain ⟨c,d⟩ := tail T hT hw
    have hn : 0 ≤ ((m:ℝ)*L T/k)^8 := even_two.mul_right 4 |>.pow_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right a hn).trans c,(mul_le_mul_of_nonneg_right b hn).trans d⟩
structure GridStep (L : ℝ → ℝ) (m k p s : ℕ) (f u f' u' : ℕ → ℝ) (F U F' U' : ℝ) :
    Prop where
  width : s ≤ k
  delta : 0 ≤ m*L p ∧ m*L p < (k:ℝ) ∧ m*L p ≤ (s:ℝ)
  step : ∀ T : ℝ, 0 < T → L (T/p) = L T - L p
  lower : ∀ j ≤ k, density p ≤ f' j ∨
    (s ≤ j ∧ f j + u (j-s) / p ≤ f' j)
  upper : ∀ j ≤ k, u j + (if j < s then density (p-1) else f (j-s)) / p ≤ u' j
  fpos : 0 ≤ F
  upos : 0 ≤ U
  ftail : F + ((k:ℝ)/(k-m*L p))^8 * max U (u (k-s)) / p ≤ F'
  utail : U + ((k:ℝ)/(k-m*L p))^8 * max F (f (k-s)) / p ≤ U'
private theorem tail_scale {x a b e u v : ℝ}
    (h : 0 < x) (ha : 0 ≤ a) (ha' : a < x) (hb : x ≤ b) (hu : 0 ≤ u)
    (small : e ≤ v) (big : x ≤ b-a → e * ((b-a)/x)^8 ≤ u) :
    e * (b/x)^8 ≤ (x/(x-a))^8 * max u v := by
  have hd : 0 < x-a := sub_pos.mpr ha'
  have h₁ : 0 ≤ x/(x-a) := by positivity
  have h₂ : 0 ≤ b-a := by linarith
  have hb' : 0 < b := h.trans_le hb
  have h₃ : 0 ≤ (x/(x-a))^8 := by positivity
  by_cases he : e ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg he (by positivity))
      (mul_nonneg h₃ (hu.trans (le_max_left _ _)))
  have he' := le_of_not_ge he
  by_cases hc : x ≤ b-a
  · have hineq : b/x ≤ x/(x-a) * ((b-a)/x) := by
      field_simp
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hb)]
    calc
      _ ≤ e * (x/(x-a) * ((b-a)/x))^8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hineq 8) he'
      _ = (x/(x-a))^8 * (e * ((b-a)/x)^8) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((big hc).trans (le_max_left _ _)) h₃
  have hineq : b/x ≤ x/(x-a) := by
    field_simp
    nlinarith only [mul_nonneg hd.le (show 0 ≤ x-(b-a) by linarith),sq_nonneg a]
  rw [mul_comm e]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hineq 8)
    (small.trans (le_max_right _ _)) he' h₃
theorem density_update (hp : p.Prime) : density p = density (p-1) - density (p-1)/p := by
  cases p with
  | zero => exact False.elim (Nat.not_prime_zero hp)
  | succ n => rw [density,ite_eq_left hp]; rfl
theorem Envelope.advance (hp : p.Prime) (G : GridStep L m k p s f u f' u' F U F' U')
    (H : Envelope L m k (p-1) f u F U) :
    Envelope L m k p f' u' F' U' := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hk : 0 < (k:ℝ) := G.delta.1.trans_lt G.delta.2.1
  have step (t T : ℝ) (hT : 0 < T) :
      error (density p) p t T = error (density (p-1)) (p-1) t T +
        -error (density (p-1)) (p-1) (t/p) (T/p) / p := by
    rw [density_update hp]
    exact error_step hp _ _ _ hT
  have child (j : ℕ) (hjs : s ≤ j) (T : ℝ) (hT : 0 < T) (hw : (j:ℝ) ≤ m*L T) :
      ((j-s:ℕ):ℝ) ≤ m*L (T/p) := by
    rw [Nat.cast_sub hjs,G.step T hT,mul_sub]
    exact sub_le_sub hw G.delta.2.2
  constructor
  · intro j hj t T hT hw
    obtain ⟨h₁,h₂⟩ := H.cells j hj t T hT hw
    constructor
    · rcases G.lower j hj with hg|⟨hjs,hg⟩
      · exact (error_le _ _ _ _ hT).trans hg
      have h₃ := (H.cells (j-s) (by omega) (t/p) (T/p) (div_pos hT hp')
        (child _ hjs T hT hw)).2
      rw [step t T hT]
      exact (add_le_add h₁ (div_le_div_of_nonneg_right h₃ hp'.le)).trans hg
    · rw [step t T hT,neg_add,←neg_div,neg_neg]
      apply le_trans _ (G.upper j hj)
      refine add_le_add h₂ (div_le_div_of_nonneg_right ?_ hp'.le)
      split
      · exact error_le _ _ _ _ (div_pos hT hp')
      · rename_i hjs
        exact (H.cells (j-s) (by omega) (t/p) (T/p) (div_pos hT hp')
          (child _ (le_of_not_gt hjs) T hT hw)).1
  intro t T hT hw
  obtain ⟨h₁,h₂⟩ := H.tail t T hT hw
  obtain ⟨h₃,h₄⟩ := H.cells (k-s) (by omega) (t/p) (T/p) (div_pos hT hp')
    (child _ G.width T hT hw)
  have hw' : m*L (T/p) = m*L T - m*L p := by rw [G.step T hT,mul_sub]
  have ht (h : (k:ℝ) ≤ m*L T - m*L p) :=
    H.tail (t/p) (T/p) (div_pos hT hp') (hw'.symm ▸ h)
  rw [step t T hT,neg_add,←neg_div,neg_neg,add_mul,add_mul,div_mul_eq_mul_div,
    div_mul_eq_mul_div]
  constructor
  · apply le_trans _ G.ftail
    refine add_le_add h₁ (div_le_div_of_nonneg_right
      (tail_scale hk G.delta.1 G.delta.2.1 hw G.upos h₄ ?_) hp'.le)
    intro h
    rw [← hw']
    exact (ht h).2
  · apply le_trans _ G.utail
    refine add_le_add h₂ (div_le_div_of_nonneg_right
      (tail_scale hk G.delta.1 G.delta.2.1 hw G.fpos h₃ ?_) hp'.le)
    intro h
    rw [← hw']
    exact (ht h).1
theorem skip_gap {q : ℕ} (hpq : q ≤ p)
    (skip : ∀ n : ℕ, q < n → n ≤ p → ¬n.Prime) :
    density p = density q ∧ error (density p) p = error (density q) q := by
  induction p, hpq using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ p h ih =>
    have hn := skip _ (by omega) le_rfl
    obtain ⟨hd,he⟩ := ih (fun n h1 h2 ↦ skip n h1 (by omega))
    rw [density,ite_eq_right hn]
    refine ⟨hd,Eq.trans ?_ he⟩
    funext t T
    exact error_not_prime hn _ _ _
theorem Envelope.skip {q : ℕ} (H : Envelope L m k q f u F U) (hpq : q ≤ p)
    (skip : ∀ n : ℕ, q < n → n ≤ p → ¬n.Prime) :
    Envelope L m k p f u F U := by
  have he := (skip_gap hpq skip).2
  constructor
  · intro j hj t T hT hw
    rw [he]
    exact H.cells _ hj t T hT hw
  · intro t T hT hw
    rw [he]
    exact H.tail t T hT hw
end
end Erdos708.ProductClock
end
