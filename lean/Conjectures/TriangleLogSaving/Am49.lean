import Mathlib

noncomputable section
namespace RR49
open Finset Filter Topology
open scoped Classical

def P (Q : ℕ) := (Finset.Icc 2 Q).filter Nat.Prime
abbrev rough (Q m : ℕ) := ∀ p ∈ P Q, ¬p ∣ m
abbrev smooth (Q s : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ s → p ≤ Q
def B (Q : ℕ) := ∏ p ∈ P Q, (1-1/(p:ℝ))⁻¹
def r (Q m : ℕ) := if 1 < m ∧ rough Q m then 1/(m:ℝ)^2 else 0
def c (Q : ℕ) := B Q ^2 * ∑' m, r Q m
def I (Q K : ℕ) := (Finset.Icc 2 K).filter (rough Q)
def w (Q K m : ℕ) := ∑ s ∈ (Finset.Icc 1 (K/m)).filter (smooth Q), 1/((s:ℝ)*m)
def V (Q K : ℕ) := ∑ m ∈ I Q K, (w Q K m)^2
def W (Q K : ℕ) := ∑ m ∈ I Q K, w Q K m


def recp : ℕ →* ℝ where
  toFun n := 1/(n:ℝ)
  map_one' := by simp
  map_mul' x y := by simp [one_div, mul_comm]

lemma smooth_mem (Q n : ℕ) : n ∈ Nat.smoothNumbers (Q+1) ↔ smooth Q n := by
  simp only [Nat.mem_smoothNumbers', Nat.lt_succ_iff, smooth]

lemma euler (Q : ℕ) : HasSum (fun n : ℕ => if smooth Q n then 1/(n:ℝ) else 0) (B Q) := by
  have hr {p : ℕ} (hp : p.Prime) : ‖recp p‖ < 1 := by
    change ‖1/(p:ℝ)‖ < 1
    have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_iff₀ (by linarith : (0:ℝ) < p)).2 (by simpa using h)
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=recp) hr (Q+1)).2
  have hp : (Q+1).primesBelow = P Q := by
    ext p
    rw [Nat.mem_primesBelow,P,mem_filter,mem_Icc,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
  rw [hp] at he
  have he' := (hasSum_subtype_iff_indicator (f:=fun n : ℕ => 1/(n:ℝ))
    (s:=Nat.smoothNumbers (Q+1)) (a:= B Q)).mp he
  convert he' using 1
  funext n
  simp [Set.indicator,smooth_mem]

lemma w_eq (Q K m : ℕ) :
    w Q K m = (∑ n ∈ range (K/m+1), if smooth Q n then 1/(n:ℝ) else 0) / m := by
  simp only [w,sum_filter,sum_div,ite_div,zero_div,div_div]
  rw [show Finset.Icc 1 (K/m) = (range (K/m+1)).erase 0 by
    ext n; simp only [mem_Icc,mem_erase,mem_range];omega]
  simp

lemma w_lim (Q m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun K : ℕ => w Q K m) atTop (𝓝 (B Q / m)) := by
  simp_rw [w_eq]
  exact ((euler Q).tendsto_sum_nat.comp
    ((tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt hm)))).div_const _

lemma w_bnd (Q K m : ℕ) :
    0 ≤ w Q K m ∧ w Q K m ≤ B Q/m := by
  rw [w_eq]
  have h (n : ℕ) : 0 ≤ if smooth Q n then 1/(n:ℝ) else 0 := by split <;> positivity
  refine ⟨div_nonneg (sum_nonneg (fun i _ => h i)) (by positivity),
      div_le_div_of_nonneg_right ?_ (by positivity)⟩
  exact ((euler Q).summable.sum_le_tsum _ (fun i _ => h i)).trans (euler Q).tsum_eq.le

lemma rough_one (Q : ℕ) : rough Q 1 :=
  fun _ hp => (mem_filter.mp hp).2.not_dvd_one

lemma factor (Q n : ℕ) (hn : 1 ≤ n) :
    ∃ m s : ℕ, 1 ≤ m ∧ rough Q m ∧ 1 ≤ s ∧ smooth Q s ∧ s*m=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hr : rough Q n
    · exact ⟨n,1,hn,hr,le_rfl,fun _ hp hd => (hp.not_dvd_one hd).elim,one_mul _⟩
    unfold rough at hr
    push Not at hr
    obtain ⟨p,hp,k,hk⟩ := hr
    obtain ⟨hpq,hp⟩ := mem_filter.mp hp
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
    have hkn : k < n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk1
    obtain ⟨m,s,hm,hr,hs,hsq,hsm⟩ := ih k hkn hk1
    refine ⟨m,p*s,hm,hr,Nat.mul_pos hp.pos hs,?_,by rw [mul_assoc,hsm,hk]⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · have e := (Nat.dvd_prime hp).mp h
      rw [e.resolve_left hq.ne_one]
      exact (mem_Icc.mp hpq).2
    · exact hsq q hq h

lemma cop {Q s m : ℕ} (hs : smooth Q s) (hm : rough Q m) : s.Coprime m := by
  refine Nat.coprime_of_dvd fun p hp hd => hm p ?_
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hs p hp hd⟩,hp⟩

lemma grouped (Q K : ℕ) (hk : 1 ≤ K) :
    W Q K + w Q K 1 = (harmonic K:ℝ) := by
  have he : I Q K = ((Icc 1 K).filter (rough Q)).erase 1 := by
    ext m
    simp only [I,mem_erase,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hm,hk'⟩,hr⟩; exact ⟨by omega, ⟨by omega,hk'⟩,hr⟩
    · rintro ⟨h,⟨hm,hk'⟩,hr⟩; exact ⟨⟨by omega,hk'⟩,hr⟩
  unfold W
  rw [he,Finset.sum_erase_add _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hk⟩,rough_one Q⟩)]
  simp only [w,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => x.2*x.1) ?_ ?_ ?_ ?_
  · rintro ⟨m,s⟩ hx
    simp only [mem_sigma,mem_filter,mem_Icc] at hx
    exact mem_Icc.mpr ⟨Nat.mul_pos hx.2.1.1 hx.1.1.1,
      (Nat.le_div_iff_mul_le hx.1.1.1).mp hx.2.1.2⟩
  · rintro ⟨m,s⟩ hm ⟨n,t⟩ hn he
    simp only [mem_sigma,mem_filter,mem_Icc] at hm hn
    change s*m=t*n at he
    have hst : s=t := Nat.dvd_antisymm
      ((cop hm.2.2 hn.1.2).dvd_of_dvd_mul_right (he ▸ dvd_mul_right s m))
      ((cop hn.2.2 hm.1.2).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right t n))
    subst t
    have hmn := Nat.mul_left_cancel hm.2.1.1 he
    subst n; rfl
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Icc.mp hn
    obtain ⟨m,s,hm,hr,hs,hss,hsn⟩ := factor Q n hl
    have hk' : s*m ≤ K := hsn.le.trans hh
    refine ⟨⟨m,s⟩,?_,hsn⟩
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,
      (Nat.le_mul_of_pos_left m hs).trans hk'⟩,hr⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,(Nat.le_div_iff_mul_le hm).mpr hk'⟩,hss⟩⟩
  · intro a _; simp only [Nat.cast_mul, one_div]

lemma r_sum (Q : ℕ) : Summable (r Q) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  · intro m; unfold r; split <;> positivity
  · intro m; unfold r; split
    · exact le_rfl
    · positivity

lemma c_pos (Q : ℕ) : 0 < c Q := by
  have hb : 0 < B Q := by
    apply prod_pos
    intro p hp
    have ht : 1 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    apply inv_pos.mpr
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by linarith : (0:ℝ) < p)).2 (by simpa using ht)
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (Q+1)
  have hr : rough Q p := by
    intro t ht hd
    obtain ⟨htq,ht⟩ := mem_filter.mp ht
    have e := ((Nat.dvd_prime h).mp hd).resolve_left ht.ne_one
    have := (mem_Icc.mp htq).2
    omega
  refine mul_pos (sq_pos_of_pos hb) ((r_sum Q).tsum_pos ?_ p ?_)
  · intro m; unfold r;split <;> positivity
  · rw [r,ite_eq_left ⟨h.one_lt,hr⟩]
    have := h.pos
    positivity

def z (Q K m : ℕ) := if m ∈ I Q K then (w Q K m)^2 else (0:ℝ)

lemma z_lim (Q m : ℕ) : Tendsto (fun K : ℕ => z Q K m) atTop (𝓝 (B Q^2*r Q m)) := by
  by_cases h : 1 < m ∧ rough Q m
  · rw [r,ite_eq_left h,← div_eq_mul_one_div,← div_pow]
    apply ((w_lim Q m h.1.le).pow 2).congr'
    filter_upwards [eventually_ge_atTop m] with K hK
    rw [z,ite_eq_left (show m ∈ I Q K from mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,hK⟩,h.2⟩)]
  · rw [r,ite_eq_right h,mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards with K
    rw [z,ite_eq_right]
    intro hm
    obtain ⟨hm,hr⟩ := mem_filter.mp hm
    exact h ⟨(mem_Icc.mp hm).1,hr⟩

lemma z_bnd (Q K m : ℕ) : ‖z Q K m‖ ≤ B Q^2*r Q m := by
  by_cases h : m ∈ I Q K
  · obtain ⟨hm,hr⟩ := mem_filter.mp h
    rw [z,ite_eq_left h,Real.norm_of_nonneg (sq_nonneg _),r,ite_eq_left ⟨(mem_Icc.mp hm).1,hr⟩,
        ← div_eq_mul_one_div,← div_pow]
    exact pow_le_pow_left₀ (w_bnd Q K m).1 (w_bnd Q K m).2 _
  · rw [z,ite_eq_right h,norm_zero]
    unfold r
    split <;> positivity

lemma V_lim (Q : ℕ) : Tendsto (V Q) atTop (𝓝 (c Q)) := by
  unfold c
  rw [← tsum_mul_left]
  apply (tendsto_tsum_of_dominated_convergence ((r_sum Q).mul_left (B Q ^ 2))
    (z_lim Q) (Eventually.of_forall (z_bnd Q))).congr'
  filter_upwards with K
  rw [tsum_eq_sum (s:=I Q K) (fun m hm => by rw [z,ite_eq_right hm])]
  exact sum_congr rfl fun m hm => ite_eq_left hm

lemma W_lim (Q : ℕ) : Tendsto (fun K : ℕ => W Q K/Real.log K) atTop (𝓝 1) := by
  have h0 := (Real.tendsto_harmonic_sub_log.sub (w_lim Q 1 le_rfl)).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [zero_add] using (show Tendsto (fun K : ℕ => W Q K/Real.log K) atTop (𝓝 (0+1)) from by
    apply (h0.add_const 1).congr'
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hl := (Real.log_pos (show 1 < (K:ℝ) by exact_mod_cast (by omega : 1 < K))).ne'
    dsimp only [Function.comp_apply]
    rw [← grouped Q K (by omega)]
    field_simp
    ring)

lemma ratio_lim (Q : ℕ) :
    Tendsto (fun K : ℕ => (W Q K)^2/(V Q K*Real.log K^2)) atTop (𝓝 (1/c Q)) := by
  have hl := ((W_lim Q).pow 2).div (V_lim Q) (c_pos Q).ne'
  simp only [one_pow,div_pow] at hl
  apply hl.congr'
  filter_upwards with K
  rw [Pi.div_apply,div_div,mul_comm (Real.log _ ^ 2)]

lemma result (Q : ℕ) :
    Summable (r Q) ∧ 0 < c Q ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      0 < V Q K ∧ |(W Q K)^2/(V Q K*Real.log K^2)-1/c Q| ≤ ε := by
  refine ⟨r_sum Q,c_pos Q,?_⟩
  intro ε he
  apply eventually_atTop.1
  filter_upwards [(V_lim Q).eventually (lt_mem_nhds (c_pos Q)),
    (Metric.tendsto_nhds.mp (ratio_lim Q)) ε he] with K hk hm
  exact ⟨hk,by rw [Real.dist_eq] at hm; exact hm.le⟩

end RR49
end

theorem Conjectures.TriangleLogSaving.Am49 :
open MeasureTheory in
open scoped Classical in
∀ Q : ℕ, 2 ≤ Q →
let P := (Finset.Icc 2 Q).filter Nat.Prime
let rough := fun m : ℕ => ∀ p ∈ P, ¬p ∣ m
let smooth := fun s : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ s → p ≤ Q
let B := ∏ p ∈ P, (1-1/(p:ℝ))⁻¹
let r := fun m : ℕ => if 1 < m ∧ rough m then 1/(m:ℝ)^2 else 0
let c := B^2 * ∑' m, r m
Summable r ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
let I := (Finset.Icc 2 K).filter rough
let w := fun m : ℕ => ∑ s ∈ (Finset.Icc 1 (K/m)).filter smooth, 1/((s:ℝ)*m)
let V := ∑ m ∈ I, (w m)^2
0 < V ∧ |(∑ m ∈ I, w m)^2 / (V*(Real.log K)^2) - 1/c| ≤ ε := by
  intro Q _
  exact RR49.result Q

