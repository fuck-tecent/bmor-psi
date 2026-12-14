import Mathlib

namespace OgpSqf
open Finset ArithmeticFunction Filter Topology
noncomputable section

def G (h d : ℕ) : ℝ := if d ∣ h then d else 0

def F (h a b : ℕ) : ℝ :=
  (moebius a : ℝ) * (moebius b : ℝ) * G h (Nat.gcd (a^2) (b^2)) /
    ((a:ℝ)^2 * (b:ℝ)^2)

lemma compat (a b h : ℕ) :
    (∃ r : ℤ, Int.ModEq (1:ℤ) r 0 ∧ (a:ℤ)^2 ∣ r ∧ (b:ℤ)^2 ∣ r+h) ↔
      Nat.gcd (a^2) (b^2) ∣ h := by
  let g := Nat.gcd (a^2) (b^2)
  constructor
  · rintro ⟨r,_,ha,hb⟩
    have u : (g:ℤ) ∣ (a:ℤ)^2 := by exact_mod_cast Nat.gcd_dvd_left (a^2) (b^2)
    have v : (g:ℤ) ∣ (b:ℤ)^2 := by exact_mod_cast Nat.gcd_dvd_right (a^2) (b^2)
    have w := dvd_sub (v.trans hb) (u.trans ha)
    rw [add_sub_cancel_left] at w
    exact_mod_cast w
  · intro hd
    obtain ⟨k,ha,hb⟩ := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hd)
      (n := a^2) (m := b^2)
    refine ⟨(k:ℤ)-h, Int.modEq_one, ?_, ?_⟩
    · have ha' := Nat.modEq_iff_dvd.mp ha.symm
      push_cast at ha'
      exact ha'
    · rw [sub_add_cancel]
      exact_mod_cast Nat.modEq_zero_iff_dvd.mp hb

lemma formula (a b h : ℕ) :
    (if 0 < a ∧ 0 < b ∧ Nat.gcd (a^2) (b^2) ∣ h then
        (moebius a : ℝ)*(moebius b : ℝ)*(1:ℕ)/Nat.lcm 1 (Nat.lcm (a^2) (b^2))
     else 0) = F h a b := by
  by_cases ha : a = 0
  · simp [ha,F]
  by_cases hb : b = 0
  · simp [hb,F]
  simp only [Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,true_and,Nat.cast_one,mul_one,
    Nat.lcm_one_left,F,G]
  split
  · have e : (Nat.gcd (a^2) (b^2) : ℝ) * Nat.lcm (a^2) (b^2) = (a:ℝ)^2 * (b:ℝ)^2 := by
      exact_mod_cast Nat.gcd_mul_lcm (a^2) (b^2)
    have hg : (Nat.gcd (a^2) (b^2) : ℝ) ≠ 0 := by positivity
    rw [← e, mul_comm (Nat.gcd (a^2) (b^2):ℝ), mul_div_mul_right _ _ hg]
  · simp

lemma conv {h : ℕ} (hh : 1 ≤ h) : Summable (fun d : ℕ × ℕ => F h d.1 d.2) := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hn : 0 ≤ fun n : ℕ => 1 / (n:ℝ)^2 := fun n => by dsimp; positivity
  refine ((hs.mul_of_nonneg hs hn hn).mul_left (h:ℝ)).of_norm_bounded ?_
  rintro ⟨a,b⟩
  have hm (n : ℕ) : |(moebius n:ℝ)| ≤ 1 := by
    exact_mod_cast (abs_moebius_le_one (n := n))
  have hg (d : ℕ) : |G h d| ≤ (h:ℝ) := by
    unfold G
    split
    · next hd => rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.le_of_dvd hh hd
    · simp
  dsimp only [F]
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (a:ℝ)^2 * (b:ℝ)^2 by positivity),
    div_mul_div_comm,← mul_div_assoc,one_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using mul_le_mul (mul_le_mul (hm a) (hm b) (abs_nonneg _) zero_le_one)
    (hg (Nat.gcd (a^2) (b^2))) (abs_nonneg _) (by norm_num)


lemma div_step {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hc : p.Coprime m)
    (f : ℕ → ℝ) :
    ∑ d ∈ (p*m).divisors, f d = ∑ d ∈ m.divisors, (f d + f (p*d)) := by
  have hpm := mul_ne_zero hp.ne_zero hm
  have e : (p*m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
    ext d
    simp only [Nat.mem_divisors,mem_union,mem_image]
    constructor
    · rintro ⟨hd,_⟩
      by_cases h : p ∣ d
      · obtain ⟨k,rfl⟩ := h
        exact Or.inr ⟨k,⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hm⟩,rfl⟩
      · exact Or.inl ⟨hp.coprime_iff_not_dvd.mpr h |>.symm.dvd_of_dvd_mul_left hd,hm⟩
    · rintro (⟨hd,_⟩|⟨k,⟨hk,_⟩,rfl⟩)
      · exact ⟨hd.trans (dvd_mul_left _ _),hpm⟩
      · exact ⟨mul_dvd_mul_left _ hk,hpm⟩
  have hdis : Disjoint m.divisors (m.divisors.image (p * ·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact hp.coprime_iff_not_dvd.mp hc ((dvd_mul_right _ _).trans (Nat.mem_divisors.mp hd).1)
  rw [e,sum_union hdis,sum_image (by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos hab),sum_add_distrib]

lemma G_mul {a b : ℕ} (hc : a.Coprime b) (h : ℕ) :
    G h (a*b) = G h a * G h b := by
  have e : a*b ∣ h ↔ a ∣ h ∧ b ∣ h :=
    ⟨fun w => ⟨(dvd_mul_right _ _).trans w,(dvd_mul_left _ _).trans w⟩,
      fun w => hc.mul_dvd_of_dvd_of_dvd w.1 w.2⟩
  by_cases ha : a ∣ h <;> by_cases hb : b ∣ h <;> simp [G,e,ha,hb]

lemma F_symm (h a b : ℕ) : F h a b = F h b a := by
  unfold F
  rw [Nat.gcd_comm,mul_comm (moebius a:ℝ),mul_comm ((a:ℝ)^2)]

lemma F_left {p a b : ℕ} (hp : p.Prime) (ha : p.Coprime a) (hb : p.Coprime b)
    (h : ℕ) : F h (p*a) b = -(1/(p:ℝ)^2)*F h a b := by
  unfold F
  rw [mul_pow,(hb.pow 2 2).gcd_mul_left_cancel,isMultiplicative_moebius.map_mul_of_coprime ha,
    moebius_apply_prime hp,Nat.cast_mul,mul_pow]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma F_both {p a b : ℕ} (hp : p.Prime) (ha : p.Coprime a) (hb : p.Coprime b)
    (h : ℕ) : F h (p*a) (p*b) = (G h (p^2)/(p:ℝ)^4)*F h a b := by
  unfold F
  rw [mul_pow,mul_pow,Nat.gcd_mul_left,G_mul ((ha.pow 2 2).of_dvd_right (Nat.gcd_dvd_left _ _)),
    isMultiplicative_moebius.map_mul_of_coprime ha,isMultiplicative_moebius.map_mul_of_coprime hb,
    moebius_apply_prime hp]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,← inv_pow]
  ring

def boxSum (h m : ℕ) := ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, F h a b

lemma box_step {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hc : p.Coprime m) (h : ℕ) :
    boxSum h (p*m) = (1-2/(p:ℝ)^2 + G h (p^2)/(p:ℝ)^4)*boxSum h m := by
  unfold boxSum
  rw [div_step hp hm hc,mul_sum]
  refine sum_congr rfl fun a ham => ?_
  rw [div_step hp hm hc,div_step hp hm hc,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun b hbm => ?_
  have ha := hc.of_dvd_right (Nat.mem_divisors.mp ham).1
  have hb := hc.of_dvd_right (Nat.mem_divisors.mp hbm).1
  rw [F_symm h a (p*b),F_left hp hb ha,F_symm h b a,F_left hp ha hb,F_both hp ha hb]
  ring


def T (n : ℕ) : ℝ := (((n:ℝ)+1)/(2*n))^3

lemma prim_step (n : ℕ) : primorial (n+1) =
    if (n+1).Prime then (n+1)*primorial n else primorial n := by
  unfold primorial
  rw [range_add_one,filter_insert]
  split
  · rw [prod_insert (by simp)]
  · rfl

lemma box_bound (h n : ℕ) : T (n+1) ≤ boxSum h (primorial (n+1)) := by
  induction n with
  | zero => norm_num [T,boxSum,F,G]
  | succ n ih =>
    let p := n+1+1
    have hp : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by unfold p; omega)
    have hpos : (0:ℝ) < p := by linarith
    let x := 1 / (p:ℝ)^2
    have hx : 0 ≤ x := by unfold x; positivity
    have hy : x ≤ 1/4 := by
      unfold x
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hf : 0 ≤ (1-x)^3 := by exact pow_nonneg (by linarith) _
    have ht : T p = (1-x)^3 * T (n+1) := by
      unfold T
      rw [← mul_pow]
      congr 1
      unfold x p
      push_cast
      field_simp
      ring
    change T p ≤ boxSum h (primorial (n+1+1))
    rw [ht,prim_step (n+1)]
    refine (mul_le_mul_of_nonneg_left ih hf).trans ?_
    have hn : 0 ≤ boxSum h (primorial (n+1)) :=
      le_trans (by unfold T; positivity) ih
    split
    · next hpr =>
      have hc := hpr.coprime_iff_not_dvd.mpr (mt hpr.dvd_primorial_iff.mp
        (Nat.not_succ_le_self (n+1)))
      rw [box_step hpr (primorial_ne_zero _) hc]
      apply mul_le_mul_of_nonneg_right _ hn
      have hG : 0 ≤ G h (p^2)/(p:ℝ)^4 := by unfold G; split <;> positivity
      change (1-x)^3 ≤ 1-2/(p:ℝ)^2 + G h (p^2)/(p:ℝ)^4
      rw [show 2/(p:ℝ)^2 = 2*x by unfold x; ring]
      nlinarith [mul_nonneg hx (show 0 ≤ 1-3*x by linarith),pow_nonneg hx 3]
    · exact mul_le_of_le_one_left hn (pow_le_one₀ (by linarith) (by linarith))

lemma box_eighth (h n : ℕ) : 1/8 ≤ boxSum h (primorial (n+1)) := by
  refine le_trans ?_ (box_bound h n)
  have u : (1:ℝ)/2 ≤ (((n+1:ℕ):ℝ)+1)/(2*((n+1:ℕ):ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  norm_num [T] at *
  exact (by norm_num : (1:ℝ)/8 = (1/2)^3).le.trans
    (pow_le_pow_left₀ (by norm_num) u 3)


-- Enlarge a finite index set by a primorial box covering all its nonzero terms.
lemma density {h : ℕ} (hh : 1 ≤ h) :
    1/8 ≤ ∑' d : ℕ × ℕ, F h d.1 d.2 := by
  classical
  let f := fun d : ℕ × ℕ => F h d.1 d.2
  by_contra! hlt
  have ht : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ d ∈ s, f d) atTop
      (𝓝 (∑' d, f d)) := (conv hh).hasSum
  obtain ⟨s,hs⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hlt))
  let n := s.sup (fun d => max d.1 d.2)
  let D := (primorial (n+1)).divisors
  have hd {a : ℕ} (ha : a ≤ n) (hf : Squarefree a) : a ∈ D :=
    Nat.mem_divisors.mpr ⟨hf.dvd_primorial.trans
      (primorial_dvd_primorial (Nat.le_succ_of_le ha)),primorial_ne_zero _⟩
  have he : ∑ d ∈ D ×ˢ D, f d = ∑ d ∈ s ∪ (D ×ˢ D), f d := by
    refine sum_subset (subset_union_right) ?_
    intro d hu hx
    have hm := (mem_union.mp hu).resolve_right hx
    have hn : max d.1 d.2 ≤ n := le_sup (f := fun e : ℕ × ℕ => max e.1 e.2) hm
    by_cases ha : Squarefree d.1
    · have hb : ¬ Squarefree d.2 := fun hb => hx (mem_product.mpr
        ⟨hd (max_le_iff.mp hn).1 ha,hd (max_le_iff.mp hn).2 hb⟩)
      simp [f,F,moebius_eq_zero_of_not_squarefree hb]
    · simp [f,F,moebius_eq_zero_of_not_squarefree ha]
  have hl : ∑ d ∈ D ×ˢ D, f d < 1/8 := he ▸ hs _ subset_union_left
  rw [sum_product] at hl
  exact (not_lt_of_ge (box_eighth h n)) hl

end
end OgpSqf

theorem Conjectures.Goldbach.Ogp00Sqf : (by
  classical
  exact
    let δ := fun (h l : ℕ) (b : ℤ) => ∑' d : ℕ × ℕ,
      if 0 < d.1 ∧ 0 < d.2 ∧ ∃ r : ℤ, Int.ModEq (l : ℤ) r b ∧ (d.1 : ℤ)^2 ∣ r ∧ (d.2 : ℤ)^2 ∣ r+h then
        (ArithmeticFunction.moebius d.1 : ℝ)*ArithmeticFunction.moebius d.2*l/Nat.lcm l (Nat.lcm (d.1^2) (d.2^2)) else (0 : ℝ)
    ∀ h : ℕ, 1 ≤ h → 1/100 ≤ δ h 1 0) := by
  classical
  intro δ h hh
  unfold δ
  refine le_trans (by norm_num : (1:ℝ)/100 ≤ 1/8) ((OgpSqf.density hh).trans ?_)
  apply le_of_eq
  apply tsum_congr
  intro d
  rw [← OgpSqf.formula d.1 d.2 h]
  simp only [Nat.cast_one, OgpSqf.compat]
