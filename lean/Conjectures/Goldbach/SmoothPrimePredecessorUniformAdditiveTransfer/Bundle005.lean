import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle004

section
section






open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace SmoothPred.V2.Primitive



def PrimitiveMod (W a b : ℕ) : Prop := (a.gcd b).Coprime W

def liftResidue (l W a : ℕ) : ℕ :=
  if h : l.Coprime W then (Nat.chineseRemainder h 0 a).val else 0

theorem lift_iff {l W a x : ℕ} (h : l.Coprime W) :
    x ≡ liftResidue l W a [MOD l*W] ↔ l ∣ x ∧ x ≡ a [MOD W] := by
  rw [liftResidue,dite_eq_left h]
  have hc := (Nat.chineseRemainder h 0 a).property
  constructor
  · intro hx
    exact ⟨Nat.modEq_zero_iff_dvd.mp ((hx.of_dvd (dvd_mul_right _ _)).trans hc.1),
      (hx.of_dvd (dvd_mul_left _ _)).trans hc.2⟩
  · rintro ⟨hx,hx'⟩
    exact Nat.chineseRemainder_modEq_unique h (Nat.modEq_zero_iff_dvd.mpr hx) hx'

theorem forced_coprime {l W a b u c : ℕ} (hp : PrimitiveMod W a b)
    (hu : u ≡ a [MOD W]) (hc : c ≡ b [MOD W]) (hlu : l ∣ u) (hlc : l ∣ c) :
    l.Coprime W := by
  let k := l.gcd W
  have hkW : k ∣ W := Nat.gcd_dvd_right _ _
  have hkl : k ∣ l := Nat.gcd_dvd_left _ _
  have ka : k ∣ a := (hu.dvd_iff hkW).mp (hkl.trans hlu)
  have kb : k ∣ b := (hc.dvd_iff hkW).mp (hkl.trans hlc)
  have hd : k ∣ (a.gcd b).gcd W := Nat.dvd_gcd (Nat.dvd_gcd ka kb) hkW
  change (a.gcd b).gcd W = 1 at hp
  rw [hp] at hd
  exact Nat.dvd_one.mp hd

theorem moebius_sum {n : ℕ} :
    ∑ l ∈ n.divisors, (μ l:ℝ) = if n=1 then 1 else 0 := by
  have hi : ∑ l ∈ n.divisors, μ l = if n=1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simpa only [Int.cast_sum,apply_ite (Int.cast : ℤ → ℝ),Int.cast_one,Int.cast_zero] using
    congrArg (Int.cast : ℤ → ℝ) hi

def moduli (N W : ℕ) : Finset ℕ := (Icc 1 N).filter (fun l => l.Coprime W)

theorem point_inversion {N W a b u c : ℕ} (hpos : 0 < u) (hN : u ≤ N)
    (hp : PrimitiveMod W a b) :
    (if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c then (1:ℝ) else 0) =
      ∑ l ∈ moduli N W, if u ≡ liftResidue l W a [MOD l*W] ∧
        c ≡ liftResidue l W b [MOD l*W] then (μ l:ℝ) else 0 := by
  have hm (l : ℕ) (hl : l ∈ moduli N W) :
      (u ≡ liftResidue l W a [MOD l*W] ∧ c ≡ liftResidue l W b [MOD l*W]) ↔
      (l ∣ u.gcd c ∧ u ≡ a [MOD W] ∧ c ≡ b [MOD W]) := by
    have h := (mem_filter.mp hl).2
    rw [lift_iff h,lift_iff h]
    constructor
    · rintro ⟨⟨hu,hu'⟩,hc,hc'⟩
      exact ⟨Nat.dvd_gcd hu hc,hu',hc'⟩
    · rintro ⟨hd,hu,hc⟩
      exact ⟨⟨hd.trans (Nat.gcd_dvd_left _ _),hu⟩,hd.trans (Nat.gcd_dvd_right _ _),hc⟩
  by_cases hres : u ≡ a [MOD W] ∧ c ≡ b [MOD W]
  · have hg : u.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_left c hpos).ne'
    have hsub : (u.gcd c).divisors ⊆ moduli N W := by
      intro l hl
      have hd := (Nat.mem_divisors.mp hl).1
      have hlu := hd.trans (Nat.gcd_dvd_left _ _)
      have hlc := hd.trans (Nat.gcd_dvd_right _ _)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hlu hpos,
        (Nat.le_of_dvd hpos hlu).trans hN⟩,forced_coprime hp hres.1 hres.2 hlu hlc⟩
    have he : (u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c) ↔ u.gcd c=1 := by
      exact ⟨fun h => h.2.2,fun h => ⟨hres.1,hres.2,h⟩⟩
    rw [if_congr he rfl rfl]
    rw [← moebius_sum]
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext l
    rw [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨hl,hcond⟩
      exact ⟨((hm l hl).mp hcond).1,hg⟩
    · intro hd
      have hl := hsub (Nat.mem_divisors.mpr hd)
      exact ⟨hl,(hm l hl).mpr ⟨hd.1,hres⟩⟩
  · have hnot : ¬(u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c) :=
      fun h => hres ⟨h.1,h.2.1⟩
    rw [ite_eq_right hnot]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (fun h => hres ((hm l hl).mp h).2)



theorem inversion {N W a b : ℕ} (hp : PrimitiveMod W a b)
    (X : Finset ℕ) (Y : ℕ → Finset ℕ) (hX : ∀ u ∈ X, 0 < u ∧ u ≤ N)
    (f : ℕ → ℕ → ℝ) :
    (∑ u ∈ X, ∑ c ∈ Y u, if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c
      then f u c else 0) =
    ∑ l ∈ moduli N W, (μ l:ℝ) *
      ∑ u ∈ X, ∑ c ∈ Y u, if u ≡ liftResidue l W a [MOD l*W] ∧
        c ≡ liftResidue l W b [MOD l*W] then f u c else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=moduli N W)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm (s:=moduli N W)]
  apply Finset.sum_congr rfl
  intro c _
  have h := congrArg (fun t : ℝ => t * f u c)
    (point_inversion (c:=c) (hX u hu).1 (hX u hu).2 hp)
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_mul,mul_ite,mul_zero] using h


def residues (m a A B : ℕ) : Finset ℕ := (Ioc A B).filter (fun x => x ≡ a [MOD m])

private theorem shifted {m a x : ℕ} (hm : 0 < m) :
    x ≡ a [MOD m] ↔ m ∣ x + (m-a % m) := by
  have ha : a ≡ a % m [MOD m] := by show a % m=a % m % m; rw [Nat.mod_mod]
  have he : m ∣ a+(m-a % m) := by
    apply (Nat.ModEq.dvd_iff (ha.add_right _) (dvd_refl m)).mpr
    rw [Nat.add_sub_of_le (Nat.mod_lt a hm).le]
  constructor
  · exact fun h => ((h.add_right _).dvd_iff (dvd_refl m)).mpr he
  · intro hx
    exact Nat.ModEq.add_right_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr hx).trans
      (Nat.modEq_zero_iff_dvd.mpr he).symm)

theorem card_residues {m : ℕ} (hm : 0 < m) (a A B : ℕ) :
    (residues m a A B).card = (B+(m-a % m))/m - (A+(m-a % m))/m := by
  let k := m-a % m
  rw [← Nat.card_Ioc]
  apply Finset.card_bij (fun x _ => (x+k)/m)
  · intro x hx
    obtain ⟨hI,hx'⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hI
    have hdiv : m ∣ x+k := (shifted hm).mp hx'
    apply mem_Ioc.mpr
    refine ⟨(Nat.div_lt_iff_lt_mul hm).mpr ?_,Nat.div_le_div_right (Nat.add_le_add_right hb k)⟩
    rw [Nat.div_mul_cancel hdiv]
    exact Nat.add_lt_add_right ha k
  · intro x hx y hy h
    have hdx : m ∣ x+k := (shifted hm).mp (mem_filter.mp hx).2
    have hdy : m ∣ y+k := (shifted hm).mp (mem_filter.mp hy).2
    have hd := congrArg (fun t => t*m) h
    rw [Nat.div_mul_cancel hdx,Nat.div_mul_cancel hdy] at hd
    omega
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
    have h1' : A+k < j*m := (Nat.div_lt_iff_lt_mul hm).mp h1
    have h2' : j*m ≤ B+k := (Nat.le_div_iff_mul_le hm).mp h2
    have he : j*m-k+k=j*m := by omega
    refine ⟨j*m-k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(shifted hm).mpr ?_⟩,?_⟩
    · change m ∣ j*m-k+k
      rw [he]; exact dvd_mul_left m j
    · rw [he,Nat.mul_div_cancel _ hm]

theorem residues_error {m : ℕ} (hm : 0 < m) (a : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    |((residues m a A B).card:ℝ) - ((B:ℝ)-A)/m| ≤ 1 := by
  let k := m-a % m
  have hd : (A+k)/m ≤ (B+k)/m := Nat.div_le_div_right (Nat.add_le_add_right hAB _)
  rw [card_residues hm, Nat.cast_sub hd]
  have hma : (m:ℝ)*↑((A+k)/m)+↑((A+k) % m)=(A:ℝ)+k := by
    exact_mod_cast Nat.div_add_mod (A+k) m
  have hmb : (m:ℝ)*↑((B+k)/m)+↑((B+k) % m)=(B:ℝ)+k := by
    exact_mod_cast Nat.div_add_mod (B+k) m
  have hla : (↑((A+k) % m):ℝ) < m := by exact_mod_cast Nat.mod_lt (A+k) hm
  have hlb : (↑((B+k) % m):ℝ) < m := by exact_mod_cast Nat.mod_lt (B+k) hm
  have h0a : (0:ℝ) ≤ ↑((A+k) % m) := by positivity
  have h0b : (0:ℝ) ≤ ↑((B+k) % m) := by positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let t := (↑((B+k)/m):ℝ)-↑((A+k)/m)
  change |t - ((B:ℝ)-A)/m| ≤ 1
  rw [abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hm']
    dsimp [t]; linarith
  · rw [sub_le_comm,le_div_iff₀ hm']
    dsimp [t]; linarith


private theorem layers (m a N : ℕ) :
    (∑ u ∈ residues m a 0 N, (u:ℝ)) =
      ∑ k ∈ range N, ((residues m a k N).card:ℝ) := by
  calc
    _ = ∑ u ∈ residues m a 0 N, ∑ k ∈ range N, if k < u then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro u hu
      have h := (mem_Ioc.mp (mem_filter.mp hu).1).2
      have hs : (range N).filter (fun k => k < u) = range u := by
        ext k; simp only [mem_filter,mem_range]; omega
      rw [sum_boole,hs,card_range]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      have hs : (residues m a 0 N).filter (fun u => k < u) = residues m a k N := by
        ext u
        simp only [residues,mem_filter,mem_Ioc]
        constructor
        · rintro ⟨⟨⟨_,h⟩,hr⟩,hl⟩; exact ⟨⟨hl,h⟩,hr⟩
        · rintro ⟨⟨hl,h⟩,hr⟩; exact ⟨⟨⟨by omega,h⟩,hr⟩,hl⟩
      rw [sum_boole,hs]

private theorem tri_sum (N : ℕ) : (∑ k ∈ range N, (k:ℝ)) = (N:ℝ)*(N-1)/2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem moment_prefix {m : ℕ} (hm : 0 < m) (a N : ℕ) :
    |(∑ u ∈ residues m a 0 N, (u:ℝ)) - (N:ℝ)^2/(2*m)| ≤ 2*(N:ℝ) := by
  have hmain : (∑ k ∈ range N, ((N:ℝ)-k)/m) = ((N:ℝ)^2+N)/(2*m) := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,sum_sub_distrib,tri_sum,sum_const,card_range,nsmul_eq_mul]
    ring
  have hsum : |(∑ k ∈ range N, ((residues m a k N).card:ℝ))-((N:ℝ)^2+N)/(2*m)| ≤ (N:ℝ) := by
    rw [← hmain, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range N, (1:ℝ) :=
        sum_le_sum fun k hk => residues_error hm a (mem_range.mp hk).le
      _ = _ := by simp
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (N:ℝ)/(2*m) ≤ N := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*m)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have h0 : (0:ℝ) ≤ (N:ℝ)/(2*m) := by positivity
  rw [layers,abs_le]
  rw [abs_le,add_div] at hsum
  constructor <;> linarith

theorem moment_interval {m A B : ℕ} (hm : 0 < m) (hAB : A ≤ B) (a : ℕ) :
    |(∑ u ∈ residues m a A B, (u:ℝ)) - ((B:ℝ)^2-A^2)/(2*m)| ≤ 4*(B:ℝ) := by
  have hsub : residues m a 0 A ⊆ residues m a 0 B := by
    intro u hu
    obtain ⟨h,hr⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hAB⟩,hr⟩
  have he : residues m a A B = residues m a 0 B \ residues m a 0 A := by
    ext u
    simp only [mem_sdiff,residues,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hl,h⟩,hr⟩
      exact ⟨⟨⟨by omega,h⟩,hr⟩,fun h' => (Nat.not_le_of_lt hl) h'.1.2⟩
    · rintro ⟨⟨⟨h0,h⟩,hr⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun h' => hn ⟨⟨h0,h'⟩,hr⟩),h⟩,hr⟩
  rw [he,sum_sdiff_eq_sub hsub,sub_div,abs_le]
  have h1 := abs_le.mp (moment_prefix hm a A)
  have h2 := abs_le.mp (moment_prefix hm a B)
  have h3 : (A:ℝ) ≤ B := by exact_mod_cast hAB
  constructor <;> linarith

noncomputable def slopingCount (m a b A B : ℕ) (α β : ℝ) : ℝ :=
  ∑ u ∈ residues m a A B, ((residues m b ⌊α*u⌋₊ ⌊β*u⌋₊).card:ℝ)

private theorem inner_error {m : ℕ} (hm : 0 < m) (b u : ℕ) {α β : ℝ}
    (ha : 0 ≤ α) (hab : α ≤ β) :
    |((residues m b ⌊α*u⌋₊ ⌊β*u⌋₊).card:ℝ)-(β-α)/m*u| ≤ 2 := by
  have hle := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α:=ℝ) u)
  have h1 := abs_le.mp (residues_error hm b (Nat.floor_mono hle))
  have h2 := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) u))
  have h3 := Nat.floor_le (mul_nonneg (ha.trans hab) (Nat.cast_nonneg (α:=ℝ) u))
  have h4 := Nat.lt_floor_add_one (α*u)
  have h5 := Nat.lt_floor_add_one (β*u)
  have h6 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h7 : (0:ℝ) < m := by exact_mod_cast hm
  have he : |((⌊β*u⌋₊:ℝ)-⌊α*u⌋₊)/m-(β-α)/m*u| ≤ 1 := by
    rw [div_mul_eq_mul_div,← sub_div,abs_le]
    rw [le_div_iff₀ h7,div_le_iff₀ h7]
    constructor <;> linarith
  rw [abs_le] at he ⊢
  constructor <;> linarith

noncomputable def area (A B : ℕ) (α β : ℝ) : ℝ := (β-α)*((B:ℝ)^2-A^2)/2



theorem sloping_error {m A B : ℕ} (hm : 0 < m) (hAB : A ≤ B)
    (a b : ℕ) {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |slopingCount m a b A B α β - area A B α β/(m:ℝ)^2| ≤ 6*(B:ℝ)/m+2 := by
  let T := residues m a A B
  have hcount : (T.card:ℝ) ≤ (B:ℝ)/m+1 := by
    have h := (abs_le.mp (residues_error hm a hAB)).2
    have hsmall : ((B:ℝ)-A)/m ≤ (B:ℝ)/m :=
      div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    dsimp [T]; linarith
  have hinner : |slopingCount m a b A B α β-(β-α)/m*(∑ u ∈ T, (u:ℝ))| ≤
      2*((B:ℝ)/m+1) := by
    unfold slopingCount
    rw [Finset.mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ T, (2:ℝ) := sum_le_sum (fun u _ => inner_error hm b u ha hab)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith
  have hactor : 0 ≤ (β-α)/(m:ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hmoment : |(β-α)/m*(∑ u ∈ T, (u:ℝ))-area A B α β/(m:ℝ)^2| ≤ 4*(B:ℝ)/m := by
    rw [show area A B α β/(m:ℝ)^2 = (β-α)/m*(((B:ℝ)^2-A^2)/(2*m)) by unfold area; ring,
      ← mul_sub,abs_mul,abs_of_nonneg hactor]
    apply (mul_le_mul_of_nonneg_left (moment_interval hm hAB a) hactor).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have h := (abs_sub_le _ ((β-α)/m*(∑ u ∈ T, (u:ℝ))) _).trans (add_le_add hinner hmoment)
  apply h.trans
  exact le_of_eq (by ring)



noncomputable def primitiveCount (W a b A B : ℕ) (α β : ℝ) : ℝ :=
  ∑ u ∈ Ioc A B, ∑ c ∈ Ioc ⌊α*u⌋₊ ⌊β*u⌋₊,
    if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c then (1:ℝ) else 0

theorem sloping_as_sum (m a b A B : ℕ) (α β : ℝ) :
    slopingCount m a b A B α β =
      ∑ u ∈ Ioc A B, ∑ c ∈ Ioc ⌊α*u⌋₊ ⌊β*u⌋₊,
        if u ≡ a [MOD m] ∧ c ≡ b [MOD m] then (1:ℝ) else 0 := by
  unfold slopingCount residues
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : u ≡ a [MOD m]
  · simp only [h,true_and,ite_true,sum_boole]
  · simp only [h,false_and,ite_false,sum_const_zero]

theorem wedge_inversion {N W a b A B : ℕ} (hp : PrimitiveMod W a b)
    (hN : B ≤ N) (α β : ℝ) :
    primitiveCount W a b A B α β =
    ∑ l ∈ moduli N W, (μ l:ℝ) *
      slopingCount (l*W) (liftResidue l W a) (liftResidue l W b) A B α β := by
  simp_rw [sloping_as_sum]
  exact inversion hp (Ioc A B) (fun u => Ioc ⌊α*u⌋₊ ⌊β*u⌋₊)
    (fun u hu => ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hu).1,
      (mem_Ioc.mp hu).2.trans hN⟩) (fun _ _ => (1:ℝ))

noncomputable def density (N W : ℕ) : ℝ :=
  ∑ l ∈ moduli N W, (μ l:ℝ)/((l*W:ℕ):ℝ)^2



theorem primitive_harmonic_error {N W a b A B : ℕ}
    (hp : PrimitiveMod W a b) (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |primitiveCount W a b A B α β - area A B α β * density N W| ≤
      (6*(B:ℝ)/W) * (∑ l ∈ Icc 1 N, 1/(l:ℝ)) + 2*(N:ℝ) := by
  rw [wedge_inversion hp hN]
  unfold density
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l ∈ moduli N W, ((6*(B:ℝ)/W)*(1/(l:ℝ))+2) := by
      apply sum_le_sum
      intro l hl
      have hl0 := (mem_Icc.mp (mem_filter.mp hl).1).1
      have hpos : 0 < l*W := Nat.mul_pos hl0 hW
      have hμ : |(μ l:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=l))
      let x := slopingCount (l*W) (liftResidue l W a) (liftResidue l W b) A B α β
      let y := area A B α β
      let d : ℝ := ((l*W:ℕ):ℝ)
      change |(μ l:ℝ)*x - y*((μ l:ℝ)/d^2)| ≤ _
      rw [show (μ l:ℝ)*x-y*((μ l:ℝ)/d^2)=(μ l:ℝ)*(x-y/d^2) by ring,abs_mul]
      calc
        _ ≤ 1*|x-y/d^2| := mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
        _ ≤ 6*(B:ℝ)/d+2 := by
          rw [one_mul]
          exact sloping_error hpos hAB _ _ ha hab hb
        _ = _ := by dsimp [d]; rw [Nat.cast_mul]; ring
    _ ≤ ∑ l ∈ Icc 1 N, ((6*(B:ℝ)/W)*(1/(l:ℝ))+2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [sum_add_distrib,← Finset.mul_sum,sum_const,Nat.card_Icc,nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      ring

private theorem harmonic_bound_real (n : ℕ) :
    (∑ j ∈ Icc 1 n, 1 / (j : ℝ)) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases h : n = 0
    · simp [h]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hp' : 0 < (n : ℝ) + 1 := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne', inv_div] at hl
    have hstep : 1 - (n : ℝ) / (n + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hstep] at hl
    push_cast
    linarith




theorem primitive_log_error {N W a b A B : ℕ}
    (hp : PrimitiveMod W a b) (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |primitiveCount W a b A B α β - area A B α β * density N W| ≤
      (6*(B:ℝ)/W) * (1 + Real.log N) + 2*(N:ℝ) :=
  (primitive_harmonic_error hp hW hAB hN ha hab hb).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (harmonic_bound_real N) (by positivity)) _)

end SmoothPred.V2.Primitive
end


section





open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace SmoothPred.V2.Primitive

private theorem abel_remainder {A B : ℕ} (hAB : A ≤ B) (f : ℕ → ℝ)
    (E : ℝ) (hprefix : ∀ j, A ≤ j → j ≤ B → |∑ u ∈ Ioc A j, f u| ≤ E) :
    |(∑ u ∈ Ioc A B, f u / u) - (∑ u ∈ Ioc A B, f u) / ((B:ℝ)+1)| ≤
      E * (1/((A:ℝ)+1)-1/((B:ℝ)+1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hprev := ih (fun j hj hj' => hprefix j hj (by omega))
    have hlast := hprefix (n+1) (by omega) le_rfl
    rw [sum_Ioc_succ_top hn] at hlast
    have hdec : 0 ≤ 1/((n:ℝ)+1)-1/((n:ℝ)+1+1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    have haux := mul_le_mul_of_nonneg_right hlast hdec
    rw [← abs_of_nonneg hdec,← abs_mul] at haux
    rw [abs_of_nonneg hdec] at haux
    rw [sum_Ioc_succ_top hn,sum_Ioc_succ_top hn,Nat.cast_succ]
    have h := (abs_add_le _ _).trans (add_le_add hprev haux)
    convert h using 1
    · congr 1
      ring
    · ring


theorem abel_rows {A B : ℕ} (hAB : A ≤ B) (f : ℕ → ℝ)
    (E : ℝ) (hprefix : ∀ j, A ≤ j → j ≤ B → |∑ u ∈ Ioc A j, f u| ≤ E) :
    |∑ u ∈ Ioc A B, f u / u| ≤ E / ((A:ℝ)+1) := by
  have h₁ := abel_remainder hAB f E hprefix
  have h₂ : |(∑ u ∈ Ioc A B, f u)/((B:ℝ)+1)| ≤ E/((B:ℝ)+1) := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < (B:ℝ)+1)]
    exact div_le_div_of_nonneg_right (hprefix B hAB le_rfl) (by positivity)
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  exact h.trans (le_of_eq (by ring))

theorem inv_sq_sum (n : ℕ) :
    (∑ l ∈ Icc 1 n, 1/(l:ℝ)^2) ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have h : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+1+1) := by
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith

theorem density_abs {N W : ℕ} (hW : 0 < W) : |density N W| ≤ 2 := by
  unfold density
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l ∈ moduli N W, 1/(l:ℝ)^2 := by
      apply sum_le_sum
      intro l hl
      have hl0 := (mem_Icc.mp (mem_filter.mp hl).1).1
      have hl' : 0 < (l:ℝ) := by exact_mod_cast hl0
      have hd : (l:ℝ) ≤ ↑(l*W) := by
        exact_mod_cast (show l ≤ l*W by simpa using Nat.mul_le_mul_left l hW)
      rw [abs_div, abs_of_nonneg (sq_nonneg ((↑(l*W)):ℝ))]
      exact (div_le_div_of_nonneg_right (show |(μ l:ℝ)| ≤ 1 by
        exact_mod_cast (abs_moebius_le_one (n:=l))) (sq_nonneg _)).trans
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl'.le hd 2))
    _ ≤ ∑ l ∈ Icc 1 N, 1/(l:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 := (inv_sq_sum N).trans (sub_le_self _ (by positivity))

noncomputable def slice (W a b : ℕ) (α β : ℝ) (u : ℕ) : ℝ :=
  ∑ c ∈ Ioc ⌊α*u⌋₊ ⌊β*u⌋₊,
    if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c then (1:ℝ) else 0

private theorem triangular_interval {A B : ℕ} (h : A ≤ B) :
    (∑ u ∈ Ioc A B, (u:ℝ)) = ((B:ℝ)^2-A^2)/2 + ((B:ℝ)-A)/2 := by
  induction B,h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn,ih,Nat.cast_succ]; ring



theorem linear_prefix_error {N W a b A B : ℕ}
    (hp : PrimitiveMod W a b) (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |∑ u ∈ Ioc A B, (slice W a b α β u - (β-α)*density N W*u)| ≤
      (6*(B:ℝ)/W) * (1 + Real.log N) + 2*(N:ℝ) + B := by
  have hD : |(β-α)*density N W| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
    refine (mul_le_mul_of_nonneg_left (density_abs hW) (sub_nonneg.mpr hab)).trans ?_
    linarith
  have h0 : (A:ℝ) ≤ B := by exact_mod_cast hAB
  have hδ : |(β-α)*density N W*(((B:ℝ)-A)/2)| ≤ (B:ℝ) := by
    rw [abs_mul,abs_of_nonneg (by linarith : (0:ℝ) ≤ ((B:ℝ)-A)/2)]
    apply (mul_le_mul_of_nonneg_right hD (by linarith : (0:ℝ) ≤ ((B:ℝ)-A)/2)).trans
    linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hmain := primitive_log_error hp hW hAB hN ha hab hb
  rw [sum_sub_distrib,← Finset.mul_sum,triangular_interval hAB]
  change |primitiveCount W a b A B α β-(β-α)*density N W*
    (((B:ℝ)^2-A^2)/2+((B:ℝ)-A)/2)| ≤ _
  rw [show (β-α)*density N W*(((B:ℝ)^2-A^2)/2+((B:ℝ)-A)/2) =
        area A B α β*density N W+(β-α)*density N W*(((B:ℝ)-A)/2) by unfold area; ring,
    ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add hmain hδ)



theorem weighted_primitive_log_error {N W a b A B : ℕ}
    (hp : PrimitiveMod W a b) (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |(∑ u ∈ Ioc A B, slice W a b α β u / u) -
      ((B:ℝ)-A)*(β-α)*density N W| ≤
      ((6*(B:ℝ)/W)*(1+Real.log N)+2*(N:ℝ)+B)/((A:ℝ)+1) := by
  let f (u : ℕ) := slice W a b α β u - (β-α)*density N W*u
  let E := (6*(B:ℝ)/W)*(1+Real.log N)+2*(N:ℝ)+B
  have hlog : 0 ≤ 1+Real.log N := by
    cases N with
    | zero => simp
    | succ n =>
      have hn := Real.log_nonneg (show (1:ℝ) ≤ ↑(n+1) by exact_mod_cast Nat.succ_pos n)
      linarith
  have hpref : ∀ j, A ≤ j → j ≤ B → |∑ u ∈ Ioc A j, f u| ≤ E := by
    intro j hj hj'
    have hcast : (j:ℝ) ≤ B := by exact_mod_cast hj'
    apply (linear_prefix_error hp hW hj (hj'.trans hN) ha hab hb).trans
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (by norm_num))
        (Nat.cast_nonneg _)) hlog) le_rfl) hcast
  have he : (∑ u ∈ Ioc A B, f u / u) = (∑ u ∈ Ioc A B, slice W a b α β u / u) -
      ((B:ℝ)-A)*(β-α)*density N W := by
    calc
      _ = ∑ u ∈ Ioc A B, (slice W a b α β u / u - (β-α)*density N W) := by
        apply sum_congr rfl
        intro u hu
        have hpos : 0 < u := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hu).1
        have hn : (u:ℝ) ≠ 0 := by positivity
        dsimp [f]
        rw [sub_div,mul_div_cancel_right₀ _ hn]
      _ = _ := by
        rw [sum_sub_distrib,sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hAB]
        ring
  rw [← he]
  exact abel_rows hAB f E hpref

end SmoothPred.V2.Primitive
end


section






open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius Topology

namespace SmoothPred.V2.Primitive

noncomputable def zetaTwo : ℝ := ∑' n : ℕ, 1/(n:ℝ)^2

noncomputable def localFactor (W : ℕ) : ℝ :=
  ∏ p ∈ W.primeFactors, (1-1/(p:ℝ)^2)

noncomputable def eulerDensity (W : ℕ) : ℝ :=
  1/(zetaTwo * localFactor W * (W:ℝ)^2)

noncomputable def muTerm (W n : ℕ) : ℝ :=
  if n.Coprime W then (μ n:ℝ)/(n:ℝ)^2 else 0

private noncomputable def invSq : ℕ →*₀ ℝ where
  toFun n := 1/(n:ℝ)^2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by simp [mul_pow,mul_comm]

private theorem muTerm_mul (W : ℕ) {m n : ℕ} (h : m.Coprime n) :
    muTerm W (m*n) = muTerm W m * muTerm W n := by
  unfold muTerm
  simp only [Nat.coprime_mul_iff_left,isMultiplicative_moebius.2 h,Int.cast_mul,Nat.cast_mul,mul_pow]
  by_cases hm : m.Coprime W
  · by_cases hn : n.Coprime W
    · rw [ite_eq_left ⟨hm,hn⟩,ite_eq_left hm,ite_eq_left hn,div_mul_div_comm]
    · rw [ite_eq_right (fun h => hn h.2),ite_eq_right hn,mul_zero]
  · rw [ite_eq_right (fun h => hm h.1),ite_eq_right hm,zero_mul]

theorem muTerm_bound (W n : ℕ) : |muTerm W n| ≤ 1/(n:ℝ)^2 := by
  unfold muTerm
  split
  · rw [abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n:=n))) (sq_nonneg _)
  · rw [abs_zero]; positivity

theorem muTerm_summable (W : ℕ) : Summable (fun n => ‖muTerm W n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]; exact muTerm_bound W n)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem muTerm_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, muTerm W (p^k)) = if p ∣ W then 1 else 1-1/(p:ℝ)^2 := by
  rw [tsum_eq_sum (s := {0,1})]
  · simp [muTerm,hp.coprime_iff_not_dvd,moebius_apply_prime hp]
    split <;> ring
  · intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [muTerm,moebius_apply_prime_pow hp hk.1,hk.2]

private theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1-1/(p:ℝ)^2 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (1:ℝ) < (p:ℝ)^2 := by nlinarith
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < (p:ℝ)^2)).mpr h')

theorem localFactor_pos (W : ℕ) : 0 < localFactor W :=
  prod_pos fun _ hp => factor_pos (Nat.mem_primeFactors.mp hp).1

private theorem finite_euler {W n : ℕ} (hW : 0 < W) (hn : W < n) :
    (∏ p ∈ n.primesBelow, ∑' k : ℕ, muTerm W (p^k)) *
    (∏ p ∈ n.primesBelow, (1-invSq p)⁻¹) * localFactor W = 1 := by
  have he : W.primeFactors = n.primesBelow.filter (fun p => p ∣ W) := by
    ext p
    simp only [Nat.mem_primeFactors,mem_filter,Nat.mem_primesBelow]
    exact ⟨fun h => ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd hW h.2.1) hn,h.1⟩,h.2.1⟩,
      fun h => ⟨h.1.2,h.2,hW.ne'⟩⟩
  unfold localFactor
  rw [he,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h := (Nat.mem_primesBelow.mp hp).2
  have hne := (factor_pos h).ne'
  rw [muTerm_prime W h]
  change (if p ∣ W then 1 else 1-1/(p:ℝ)^2) * (1-1/(p:ℝ)^2)⁻¹ * _ = 1
  split <;> simp only [*,one_mul,mul_one,inv_mul_cancel₀ hne,mul_inv_cancel₀ hne]

theorem euler_identity {W : ℕ} (hW : 0 < W) :
    (∑' n : ℕ, muTerm W n) * zetaTwo * localFactor W = 1 := by
  have hz : Summable (fun n => ‖invSq n‖) :=
    (show Summable invSq from Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).norm
  have h₁ := EulerProduct.eulerProduct (f := muTerm W) (by simp [muTerm])
    (fun {_ _} h => muTerm_mul W h) (muTerm_summable W) (by simp [muTerm])
  have h₂ := EulerProduct.eulerProduct_completely_multiplicative hz
  apply tendsto_nhds_unique ((h₁.mul h₂).mul_const (localFactor W))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop W] with n hn
  exact (finite_euler hW hn).symm

private theorem partial_tail (W : ℕ) {N : ℕ} (hN : 0 < N) {M : ℕ} (hm : N ≤ M) :
    |(∑ n ∈ range (N+1), muTerm W n) - (∑ n ∈ range (M+1), muTerm W n)| ≤
      1/(N:ℝ)-1/(M:ℝ) := by
  induction M,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm' : (0:ℝ) < m := by exact_mod_cast hN.trans_le hm
    have he : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ)-1/((m:ℝ)+1) := by
      field_simp
      linarith
    have hb := muTerm_bound W (m+1)
    rw [Nat.cast_succ] at hb
    rw [sum_range_succ (muTerm W) (m+1),← sub_sub,Nat.cast_succ]
    exact (abs_sub _ _).trans ((add_le_add ih (hb.trans he)).trans (by linarith))

theorem muTerm_tail (W : ℕ) {N : ℕ} (hN : 0 < N) :
    |(∑ n ∈ range (N+1), muTerm W n) - (∑' n : ℕ, muTerm W n)| ≤ 1/(N:ℝ) := by
  have hs := (muTerm_summable W).of_norm.hasSum.tendsto_sum_nat
  have h := hs.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  apply le_of_tendsto ((tendsto_const_nhds.sub h).abs)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (partial_tail W hN hm).trans (sub_le_self _ (by positivity))

theorem density_range (W N : ℕ) :
    density N W = (∑ n ∈ range (N+1), muTerm W n)/(W:ℝ)^2 := by
  have hi : Icc 1 N = Ico 1 (N+1) := by ext x; simp
  have he : (∑ n ∈ Icc 1 N, muTerm W n) = (∑ n ∈ range (N+1), muTerm W n) := by
    rw [hi,sum_Ico_eq_sub _ (by omega)]
    simp [muTerm]
  rw [← he,div_eq_mul_inv,Finset.sum_mul,density,moduli,sum_filter]
  apply sum_congr rfl
  intro n _
  unfold muTerm
  split <;> simp [mul_pow,div_eq_mul_inv]; ring

theorem density_limit {W : ℕ} (hW : 0 < W) :
    (∑' n : ℕ, muTerm W n)/(W:ℝ)^2 = eulerDensity W := by
  have he := euler_identity hW
  rw [mul_assoc] at he
  have hn := right_ne_zero_of_mul_eq_one he
  rw [eulerDensity,div_mul_eq_div_div]
  exact congrArg (fun x : ℝ => x/(W:ℝ)^2) ((eq_div_iff hn).mpr he)

theorem density_tail {N W : ℕ} (hN : 0 < N) (hW : 0 < W) :
    |density N W-eulerDensity W| ≤ 1/((N:ℝ)*W^2) := by
  rw [density_range,← density_limit hW,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (W:ℝ)),
      div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (muTerm_tail W hN) (sq_nonneg _)

private theorem transfer_density {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {T X E : ℝ} (ht : 0 ≤ T) (he : |X-T*density N W| ≤ E) :
    |X-T*eulerDensity W| ≤ E + T/((N:ℝ)*W^2) := by
  rw [show X-T*eulerDensity W = X-T*density N W+T*(density N W-eulerDensity W) by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add he ?_
  rw [abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left (density_tail hN hW) ht).trans (le_of_eq (by ring))

theorem primitive_euler_error {N W a b A B : ℕ}
    (hp : PrimitiveMod W a b) (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N) (hpos : 0 < N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |primitiveCount W a b A B α β-area A B α β*eulerDensity W| ≤
      (6*(B:ℝ)/W)*(1+Real.log N)+2*(N:ℝ)+area A B α β/((N:ℝ)*W^2) := by
  apply transfer_density hpos hW _ (primitive_log_error hp hW hAB hN ha hab hb)
  have h : (A:ℝ) ≤ B := by exact_mod_cast hAB
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hab)
    (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg A) h 2))) (by norm_num)

theorem weighted_primitive_euler_error {N W a b A B : ℕ}
    (hp : PrimitiveMod W a b) (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N) (hpos : 0 < N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1) :
    |(∑ u ∈ Ioc A B, slice W a b α β u / u) -
      ((B:ℝ)-A)*(β-α)*eulerDensity W| ≤
      ((6*(B:ℝ)/W)*(1+Real.log N)+2*(N:ℝ)+B)/((A:ℝ)+1) +
        ((B:ℝ)-A)*(β-α)/((N:ℝ)*W^2) := by
  have h : (A:ℝ) ≤ B := by exact_mod_cast hAB
  exact transfer_density hpos hW (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab))
    (weighted_primitive_log_error hp hW hAB hN ha hab hb)

end SmoothPred.V2.Primitive
end


section






open Finset

namespace SmoothPred.V2

section Second

variable {R : Type*} [CommRing R] {u c v d : R}


def Completion (u c : R) := {p : R × R // u*p.2-c*p.1=1}

instance [Fintype R] [DecidableEq R] : Fintype (Completion u c) := by
  unfold Completion
  infer_instance



def completionEquiv (h : u*d-c*v=1) : R ≃ Completion u c where
  toFun k := ⟨(v+k*u,d+k*c),by
    change u*(d+k*c)-c*(v+k*u)=1
    calc
      _ = u*d-c*v := by ring
      _ = _ := h⟩
  invFun p := d*p.1.1-v*p.1.2
  left_inv k := by
    change d*(v+k*u)-v*(d+k*c)=k
    calc
      _ = k*(u*d-c*v) := by ring
      _ = _ := by rw [h,mul_one]
  right_inv p := by
    rcases p with ⟨⟨a,b⟩,h'⟩
    change u*b-c*a=1 at h'
    apply Subtype.ext
    apply Prod.ext
    · change v+(d*a-v*b)*u=a
      calc
        _ = v*(u*b-c*a)+(d*a-v*b)*u := by rw [h',mul_one]
        _ = a*(u*d-c*v) := by ring
        _ = _ := by rw [h,mul_one]
    · change d+(d*a-v*b)*c=b
      calc
        _ = d*(u*b-c*a)+(d*a-v*b)*c := by rw [h',mul_one]
        _ = b*(u*d-c*v) := by ring
        _ = _ := by rw [h,mul_one]

theorem completion_count {q : ℕ} [NeZero q] {u c v d : ZMod q}
    (h : u*d-c*v=1) : Fintype.card (Completion u c) = q :=
  (Fintype.card_congr (completionEquiv h)).symm.trans (ZMod.card q)

theorem sum_completions [Fintype R] [DecidableEq R] {M : Type*} [AddCommMonoid M]
    (h : u*d-c*v=1) (f : R × R → M) :
    ∑ p : Completion u c, f p.1 = ∑ k : R, f (v+k*u,d+k*c) := by
  symm
  exact Fintype.sum_equiv (completionEquiv h) _ _ (fun _ => rfl)


theorem completion_iff {a b k : R} (h : u*d-c*v=1) (h' : u*b-c*a=1) :
    (v+k*u=a ∧ d+k*c=b) ↔ k=d*a-v*b := by
  let p : Completion u c := ⟨(a,b),h'⟩
  have hc : ((completionEquiv h) k = p) ↔ k=(completionEquiv h).symm p :=
    (completionEquiv h).eq_symm_apply.symm
  change (v+k*u=a ∧ d+k*c=b) ↔ k=(completionEquiv h).symm p
  rw [← hc]
  exact ⟨fun he => Subtype.ext (Prod.ext he.1 he.2),
         fun he => ⟨congrArg (fun t => t.1.1) he,congrArg (fun t => t.1.2) he⟩⟩

end Second

section Line

variable {R : Type*} [CommRing R] {x y z w : R}

def lineRow (x y t : R) : R × R := (-(t*y),t*x)

theorem line_inverse (h : x*w-y*z=1) (t : R) :
    (lineRow x y t).1*z+(lineRow x y t).2*w=t := by
  calc
    _ = t*(x*w-y*z) := by unfold lineRow; dsimp; ring
    _ = _ := by rw [h,mul_one]

theorem line_inj (h : x*w-y*z=1) : Function.Injective (lineRow x y) := by
  intro t t' he
  exact (line_inverse h t).symm.trans
    ((congrArg (fun p : R × R => p.1*z+p.2*w) he).trans (line_inverse h t'))

theorem line_recover (h : x*w-y*z=1) (p : R × R) (hp : p.1*x+p.2*y=0) :
    lineRow x y (p.1*z+p.2*w) = p := by
  apply Prod.ext
  · calc
      _ = p.1*(x*w-y*z)-w*(p.1*x+p.2*y) := by unfold lineRow; dsimp; ring
      _ = p.1 := by rw [h,hp,mul_one,mul_zero,sub_zero]
  · calc
      _ = p.2*(x*w-y*z)+z*(p.1*x+p.2*y) := by unfold lineRow; dsimp; ring
      _ = p.2 := by rw [h,hp,mul_one,mul_zero,add_zero]

variable [Fintype R] [DecidableEq R]

def lineSet (x y : R) : Finset (R × R) :=
  (univ.erase (0:R)).image (lineRow x y)

theorem mem_lineSet_iff (h : x*w-y*z=1) (p : R × R) :
    p ∈ lineSet x y ↔ p ≠ (0,0) ∧ p.1*x+p.2*y=0 := by
  constructor
  · intro hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    refine ⟨fun he => (mem_erase.mp ht).1 (line_inj h (he.trans ?_)),?_⟩
    · simp [lineRow]
    · unfold lineRow; dsimp; ring
  · rintro ⟨hp,hp'⟩
    have he := line_recover h p hp'
    refine mem_image.mpr ⟨_,mem_erase.mpr ⟨?_,mem_univ _⟩,he⟩
    intro hz
    rw [hz] at he
    exact hp (by simpa [lineRow] using he.symm)

theorem card_lineSet {p : ℕ} [NeZero p] {x y z w : ZMod p} (h : x*w-y*z=1) :
    (lineSet x y).card = p-1 := by
  unfold lineSet
  rw [card_image_of_injective _ (line_inj h),card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card]



theorem card_line_mass {p : ℕ} [NeZero p] {x y z w : ZMod p} (h : x*w-y*z=1) :
    (p+1)*(lineSet x y).card =
      ((univ : Finset (ZMod p × ZMod p)).erase (0,0)).card := by
  rw [card_lineSet h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,
    ZMod.card]
  have hp : p ≠ 0 := NeZero.ne p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [Nat.succ_sub_one]
  have hx : (k.succ+1)*k+1=k.succ*k.succ := by simp [Nat.succ_eq_add_one]; ring
  omega

theorem sum_lineSet {M : Type*} [AddCommMonoid M]
    (h : x*w-y*z=1) (f : R × R → M) :
    ∑ a ∈ lineSet x y, f a = ∑ t ∈ (univ.erase 0 : Finset R), f (lineRow x y t) := by
  exact sum_image (line_inj h).injOn

end Line

section CRT



def project (n : ℕ) {m : ℕ} (r : ZMod m × ZMod m) : ZMod n × ZMod n :=
  (r.1.val,r.2.val)

theorem project_refl {n : ℕ} [NeZero n] (r : ZMod n × ZMod n) :
    project n r = r := by simp [project]

private theorem reduce_val {n k : ℕ} [NeZero k] (h : n ∣ k) (a : ℕ) :
    (((a:ZMod k).val : ℕ) : ZMod n) = a := by
  have he := congrArg (ZMod.castHom h (ZMod n)) (ZMod.natCast_zmod_val (a:ZMod k))
  simpa only [map_natCast] using he

theorem project_trans {m n k : ℕ} [NeZero k] (h : n ∣ k)
    (r : ZMod m × ZMod m) : project n (project k r) = project n r := by
  exact Prod.ext (reduce_val h _) (reduce_val h _)


def splitRows {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n) × ZMod (m*n)) ≃ (ZMod m × ZMod m) × (ZMod n × ZMod n) where
  toFun r := (((ZMod.chineseRemainder h r.1).1,(ZMod.chineseRemainder h r.2).1),
              ((ZMod.chineseRemainder h r.1).2,(ZMod.chineseRemainder h r.2).2))
  invFun r := ((ZMod.chineseRemainder h).symm (r.1.1,r.2.1),
               (ZMod.chineseRemainder h).symm (r.1.2,r.2.2))
  left_inv r := by simp
  right_inv r := by simp

theorem splitRows_apply {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (r : ZMod (m*n) × ZMod (m*n)) :
    splitRows h r = (project m r,project n r) := by
  have hc (a : ZMod (m*n)) : ZMod.chineseRemainder h a = ((a.val : ZMod m),(a.val : ZMod n)) := by
    calc
      _ = ZMod.chineseRemainder h (a.val : ZMod (m*n)) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [map_natCast]; rfl
  change (((ZMod.chineseRemainder h r.1).1,(ZMod.chineseRemainder h r.2).1),
    ((ZMod.chineseRemainder h r.1).2,(ZMod.chineseRemainder h r.2).2)) = _
  rw [hc,hc]
  rfl

variable {q : ℕ} (r : ZMod q × ZMod q)
  (F : ∀ p : ℕ, Finset (ZMod p × ZMod p))



def admissible (P : Finset ℕ) {M : ℕ} (t : ZMod M × ZMod M) : Prop :=
  project q t = r ∧ ∀ p ∈ P, project p t ∈ F p

noncomputable def allowed (P : Finset ℕ) (M : ℕ) [NeZero M] :
    Finset (ZMod M × ZMod M) := by
  classical
  exact univ.filter (admissible r F P)

@[simp] theorem mem_allowed {P : Finset ℕ} {M : ℕ} [NeZero M] (t : ZMod M × ZMod M) :
    t ∈ allowed r F P M ↔ admissible r F P t := by
  classical
  simp [allowed]

theorem split_allowed {P : Finset ℕ} {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (hq : q ∣ n) (hP : ∀ p ∈ P, p ∣ n)
    (t : ZMod (m*n) × ZMod (m*n)) :
    t ∈ allowed r F (insert m P) (m*n) ↔
      splitRows hmn t ∈ (F m) ×ˢ allowed r F P n := by
  rw [splitRows_apply,mem_product,mem_allowed,mem_allowed]
  unfold admissible
  dsimp only
  rw [project_trans hq]
  constructor
  · rintro ⟨he,ht⟩
    refine ⟨ht m (mem_insert_self _ _),he,?_⟩
    intro p hp
    rw [project_trans (hP p hp)]
    exact ht p (mem_insert_of_mem hp)
  · rintro ⟨hm,he,ht⟩
    refine ⟨he,?_⟩
    intro p hp
    rcases mem_insert.mp hp with h|h
    · subst p; exact hm
    · rw [← project_trans (hP p h) t]
      exact ht p h



theorem sum_split_allowed {P : Finset ℕ} {m n : ℕ} [NeZero m] [NeZero n]
    {A : Type*} [AddCommMonoid A] (hmn : m.Coprime n) (hq : q ∣ n)
    (hP : ∀ p ∈ P, p ∣ n) (f : ZMod (m*n) × ZMod (m*n) → A) :
    ∑ t ∈ allowed r F (insert m P) (m*n), f t =
      ∑ x ∈ F m, ∑ y ∈ allowed r F P n, f ((splitRows hmn).symm (x,y)) := by
  rw [← Finset.sum_product (F m) (allowed r F P n)
    (fun t => f ((splitRows hmn).symm t))]
  apply Finset.sum_bij (fun t _ => splitRows hmn t)
  · exact fun t ht => (split_allowed r F hmn hq hP t).mp ht
  · exact fun _ _ _ _ h => (splitRows hmn).injective h
  · intro t ht
    refine ⟨(splitRows hmn).symm t, ?_, (splitRows hmn).apply_symm_apply t⟩
    rw [split_allowed r F hmn hq hP, Equiv.apply_symm_apply]
    exact ht
  · intro t _
    exact (congrArg f ((splitRows hmn).symm_apply_apply t)).symm

theorem card_split_allowed {P : Finset ℕ} {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (hq : q ∣ n) (hP : ∀ p ∈ P, p ∣ n) :
    (allowed r F (insert m P) (m*n)).card = (F m).card * (allowed r F P n).card := by
  have e := sum_split_allowed r F hmn hq hP (fun _ => (1:ℕ))
  simpa [Finset.sum_const,nsmul_eq_mul] using e

private theorem coprime_prod {m : ℕ} (P : Finset ℕ) (h : ∀ p ∈ P, m.Coprime p) :
    m.Coprime (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul_right
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem card_allowed [NeZero q] (P : Finset ℕ) {M : ℕ} [NeZero M]
    (hM : M = (∏ p ∈ P, p)*q)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, p.Coprime q) :
    (allowed r F P M).card = ∏ p ∈ P, (F p).card := by
  induction P using Finset.induction_on generalizing M with
  | empty =>
    simp only [prod_empty,one_mul] at hM
    subst M
    have he : allowed r F ∅ q = {r} := by
      ext t
      simp [admissible,project_refl]
    rw [he,card_singleton,prod_empty]
  | @insert p s hp ih =>
    have hps : ∀ a ∈ s, a.Prime := fun a ha => hprime a (mem_insert_of_mem ha)
    have hqs : ∀ a ∈ s, a.Coprime q := fun a ha => hcop a (mem_insert_of_mem ha)
    have pp := hprime p (mem_insert_self _ _)
    have : NeZero p := ⟨pp.ne_zero⟩
    let n := (∏ a ∈ s, a)*q
    have : NeZero n := ⟨Nat.mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun a ha => (hps a ha).ne_zero) (NeZero.ne q)⟩
    have hm : M = p*n := by rw [hM,prod_insert hp,mul_assoc]
    clear hM
    subst M
    have hpn : p.Coprime n :=
      (coprime_prod s (fun a ha => (Nat.coprime_primes pp (hps a ha)).mpr
        (by intro e; subst a; exact hp ha))).mul_right (hcop p (mem_insert_self _ _))
    have hqn : q ∣ n := dvd_mul_left _ _
    have hsn : ∀ a ∈ s, a ∣ n := fun a ha => dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem (fun a => a) ha) _
    rw [card_split_allowed r F hpn hqn hsn,ih (M:=n) rfl hps hqs,prod_insert hp]



theorem card_allowed_lines [NeZero q] (P : Finset ℕ) {M : ℕ} [NeZero M]
    (hM : M = (∏ p ∈ P, p)*q) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime q)
    (hline : ∀ p ∈ P, ∃ x y z w : ZMod p, x*w-y*z=1 ∧
      ∀ t : ZMod p × ZMod p, t ∈ F p ↔ t ≠ (0,0) ∧ t.1*x+t.2*y=0) :
    (allowed r F P M).card = ∏ p ∈ P, (p-1) := by
  rw [card_allowed r F P hM hprime hcop]
  apply prod_congr rfl
  intro p hp
  have : NeZero p := ⟨(hprime p hp).ne_zero⟩
  obtain ⟨x,y,z,w,hdet,hmem⟩ := hline p hp
  have hF : F p = lineSet x y := by
    ext t
    rw [hmem,mem_lineSet_iff hdet]
  rw [hF,card_lineSet hdet]

end CRT


section Interval


def grid (A B base step : ℤ) : Finset ℤ := Ioc ((A-base)/step) ((B-base)/step)

theorem mem_grid {A B base step j : ℤ} (hstep : 0 < step) :
    j ∈ grid A B base step ↔ A < base+j*step ∧ base+j*step ≤ B := by
  unfold grid
  rw [mem_Ioc,Int.ediv_lt_iff_lt_mul hstep,Int.le_ediv_iff_mul_le hstep]
  omega



theorem grid_error {A B base step : ℤ} (hstep : 0 < step) (hAB : A ≤ B) :
    -step < step*((grid A B base step).card:ℤ)-(B-A) ∧
    step*((grid A B base step).card:ℤ)-(B-A) < step := by
  have hdiff := Int.ediv_le_ediv hstep (show A-base ≤ B-base by omega)
  unfold grid
  rw [Int.card_Ioc,Int.toNat_of_nonneg (sub_nonneg.mpr hdiff),mul_sub]
  have ha := Int.mul_ediv_add_emod (A-base) step
  have hb := Int.mul_ediv_add_emod (B-base) step
  have ha0 := Int.emod_nonneg (A-base) hstep.ne'
  have hb0 := Int.emod_nonneg (B-base) hstep.ne'
  have ha1 := Int.emod_lt_of_pos (A-base) hstep
  have hb1 := Int.emod_lt_of_pos (B-base) hstep
  omega

def shiftedRow (u c v d r q j : ℤ) : ℤ × ℤ :=
  (v+(r+j*q)*u,d+(r+j*q)*c)

def lowerRows (A B u c v d r q : ℤ) : Finset (ℤ × ℤ) :=
  (grid A B (v+r*u) (q*u)).image (shiftedRow u c v d r q)

theorem shiftedRow_inj {u c v d r q : ℤ} (hu : 0 < u) (hq : 0 < q) :
    Function.Injective (shiftedRow u c v d r q) := by
  intro j k he
  have h1 : v+(r+j*q)*u=v+(r+k*q)*u := congrArg Prod.fst he
  have h2 := mul_right_cancel₀ hu.ne' (add_left_cancel h1)
  exact mul_right_cancel₀ hq.ne' (add_left_cancel h2)




theorem mem_lowerRows {A B u c v d r q a b : ℤ}
    (h : u*d-c*v=1) (hu : 0 < u) (hq : 0 < q) :
    (a,b) ∈ lowerRows A B u c v d r q ↔
      A < a ∧ a ≤ B ∧ u*b-c*a=1 ∧ q ∣ a-(v+r*u) ∧ q ∣ b-(d+r*c) := by
  constructor
  · intro hp
    obtain ⟨j,hj,e⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := Prod.mk.inj e
    change v+(r+j*q)*u=a at ha
    change d+(r+j*q)*c=b at hb
    subst a b
    have hgrid := (mem_grid (mul_pos hq hu)).mp hj
    rw [show v+r*u+j*(q*u)=v+(r+j*q)*u by ring] at hgrid
    refine ⟨hgrid.1,hgrid.2,?_,⟨j*u,?_⟩,⟨j*c,?_⟩⟩
    · calc
        _ = u*d-c*v := by ring
        _ = _ := h
    · ring
    · ring
  · rintro ⟨ha,hb,h',hx,hy⟩
    obtain ⟨i,hi⟩ := hx
    obtain ⟨l,hl⟩ := hy
    let k := d*a-v*b
    have hparam : v+k*u=a ∧ d+k*c=b := (completion_iff h h').mpr rfl
    have hk : k=r+(d*i-v*l)*q := by
      calc
        _ = r*(u*d-c*v)+(d*(a-(v+r*u))-v*(b-(d+r*c))) := by dsimp [k]; ring
        _ = _ := by rw [h,hi,hl]; ring
    refine mem_image.mpr ⟨d*i-v*l,?_,?_⟩
    · apply (mem_grid (mul_pos hq hu)).mpr
      rw [show v+r*u+(d*i-v*l)*(q*u)=v+k*u by rw [hk]; ring,hparam.1]
      exact ⟨ha,hb⟩
    · unfold shiftedRow
      rw [← hk,hparam.1,hparam.2]

theorem lowerRows_error {A B u c v d r q : ℤ} (hu : 0 < u) (hq : 0 < q) (hAB : A ≤ B) :
    -(q*u) < q*u*((lowerRows A B u c v d r q).card:ℤ)-(B-A) ∧
    q*u*((lowerRows A B u c v d r q).card:ℤ)-(B-A) < q*u := by
  unfold lowerRows
  rw [card_image_of_injective _ (shiftedRow_inj hu hq)]
  exact grid_error (mul_pos hq hu) hAB

theorem lowerRows_sum {A B u c v d r q : ℤ} {M : Type*} [AddCommMonoid M]
    (hu : 0 < u) (hq : 0 < q) (f : ℤ × ℤ → M) :
    ∑ t ∈ lowerRows A B u c v d r q, f t =
      ∑ j ∈ grid A B (v+r*u) (q*u), f (shiftedRow u c v d r q j) :=
  sum_image (shiftedRow_inj hu hq).injOn




def rowResidue {q : ℕ} (v d : ℤ) (a b : ZMod q) : ℤ :=
  (((d:ZMod q)*a-(v:ZMod q)*b).val:ℤ)

theorem rowResidue_spec {q : ℕ} [NeZero q] {u c v d : ℤ} {a b : ZMod q}
    (h : u*d-c*v=1) (h' : (u:ZMod q)*b-(c:ZMod q)*a=1) :
    ((v+rowResidue v d a b*u : ℤ): ZMod q)=a ∧
    ((d+rowResidue v d a b*c : ℤ): ZMod q)=b := by
  have h0 : (u:ZMod q)*d-(c:ZMod q)*v=1 := by
    exact_mod_cast congrArg (fun t : ℤ => (t:ZMod q)) h
  simp only [Int.cast_add,Int.cast_mul]
  apply (completion_iff h0 h').mpr
  unfold rowResidue
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem mem_prescribed_lowerRows {q : ℕ} [NeZero q]
    {A B u c v d m n : ℤ} {a b : ZMod q}
    (h : u*d-c*v=1) (hu : 0 < u) (h' : (u:ZMod q)*b-(c:ZMod q)*a=1) :
    (m,n) ∈ lowerRows A B u c v d (rowResidue v d a b) q ↔
      A < m ∧ m ≤ B ∧ u*n-c*m=1 ∧ (m:ZMod q)=a ∧ (n:ZMod q)=b := by
  have hq : 0 < (q:ℤ) := by have h₁ := NeZero.ne q; omega
  rw [mem_lowerRows h hu hq]
  obtain ⟨ha,hb⟩ := rowResidue_spec h h'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub,Int.cast_sub,ha,hb,sub_eq_zero,sub_eq_zero]

end Interval




theorem all_line_mass {q : ℕ} [NeZero q] (r : ZMod q × ZMod q)
    (F : ∀ p : ℕ, Finset (ZMod p × ZMod p)) (P : Finset ℕ) {M : ℕ} [NeZero M]
    (hM : M = (∏ p ∈ P, p)*q) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime q)
    (hline : ∀ p ∈ P, ∃ x y z w : ZMod p, x*w-y*z=1 ∧
      ∀ t : ZMod p × ZMod p, t ∈ F p ↔ t ≠ (0,0) ∧ t.1*x+t.2*y=0) :
    (∏ p ∈ P, (p+1)) * (allowed r F P M).card = ∏ p ∈ P, (p^2-1) := by
  rw [card_allowed_lines r F P hM hprime hcop hline,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hprime p hp).ne_zero
  rw [Nat.succ_sub_one]
  have hx : (k.succ+1)*k+1=k.succ^2 := by simp [Nat.succ_eq_add_one]; ring
  omega

end SmoothPred.V2
end


section







open Finset
namespace SmoothPred.V2.Primitive

variable {q : ℕ} [NeZero q]

def prescribed (C D : ℤ) (x y : ZMod q) (u c : ℕ) : Finset (ℤ × ℤ) :=
  lowerRows C D u c (-(u.gcdB c)) (u.gcdA c)
    (rowResidue (-(u.gcdB c)) (u.gcdA c) x y) q

theorem mem_prescribed {C D v d : ℤ} {x y : ZMod q} {W a b u c : ℕ}
    (hu : 0 < u) (hc : u.Coprime c) (hq : q ∣ W)
    (hua : u ≡ a [MOD W]) (hcb : c ≡ b [MOD W])
    (hdet : (a:ZMod q)*y-(b:ZMod q)*x=1) :
    (v,d) ∈ prescribed C D x y u c ↔
      C < v ∧ v ≤ D ∧ (u:ℤ)*d-(c:ℤ)*v=1 ∧ (v:ZMod q)=x ∧ (d:ZMod q)=y := by
  have h : (u:ℤ)*u.gcdA c-(c:ℤ)*(-u.gcdB c)=1 := by
    rw [mul_neg,sub_neg_eq_add,← Nat.gcd_eq_gcd_ab,hc.gcd_eq_one, Nat.cast_one]
  apply mem_prescribed_lowerRows h (by exact_mod_cast hu)
  rw [Int.cast_natCast,Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff u a q).mpr (hua.of_dvd hq),
    (ZMod.natCast_eq_natCast_iff c b q).mpr (hcb.of_dvd hq),hdet]

noncomputable def lengthQ (C D : ℤ) (q : ℕ) : ℝ := ((D:ℝ)-C)/q

theorem prescribed_round {C D : ℤ} (hCD : C ≤ D) (x y : ZMod q) {u : ℕ} (hu : 0 < u)
    (c : ℕ) :
    |((prescribed C D x y u c).card : ℝ)-lengthQ C D q/u| ≤ 1 := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have he : -((q:ℤ)*u) < (q:ℤ)*u*((prescribed C D x y u c).card:ℤ)-(D-C) ∧
      (q:ℤ)*u*((prescribed C D x y u c).card:ℤ)-(D-C) < (q:ℤ)*u :=
    lowerRows_error (by exact_mod_cast hu) (by exact_mod_cast hq) hCD
  have hr : |(q:ℝ)*u*((prescribed C D x y u c).card:ℝ)-((D:ℝ)-C)| < (q:ℝ)*u := by
    rw [abs_lt]
    exact_mod_cast he
  rw [lengthQ, div_div,← mul_div_cancel_left₀ ((prescribed C D x y u c).card:ℝ)
    (show (q:ℝ)*u ≠ 0 by positivity),← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < q*u)]
  exact (div_le_one (by positivity)).mpr hr.le

noncomputable def rootsAt (W a b : ℕ) (α β : ℝ) (C D : ℤ) (x y : ZMod q) (u : ℕ) : ℝ :=
  ∑ c ∈ Ioc ⌊α*u⌋₊ ⌊β*u⌋₊,
    if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c then
      ((prescribed C D x y u c).card:ℝ) else 0

theorem rootsAt_round (W a b : ℕ) (α : ℝ) {β : ℝ} (hb : β ≤ 1)
    {C D : ℤ} (hCD : C ≤ D) (x y : ZMod q) {u : ℕ} (hu : 0 < u) :
    |rootsAt W a b α β C D x y u-lengthQ C D q*(slice W a b α β u / u)| ≤ u := by
  rw [rootsAt,slice,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _c ∈ Ioc ⌊α*u⌋₊ ⌊β*u⌋₊, (1:ℝ) := by
      apply sum_le_sum
      intro c _
      split
      · rw [one_mul,← div_eq_mul_inv]
        exact prescribed_round hCD x y hu c
      · simp
    _ ≤ u := by
      rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.floor_le_of_le
        (mul_le_of_le_one_left (Nat.cast_nonneg u) hb))

noncomputable def rowMain (W : ℕ) (α β : ℝ) (C D : ℤ) (q : ℕ) : ℝ :=
  lengthQ C D q * ((β-α)*eulerDensity W)

noncomputable def prefixBudget (N W A : ℕ) (C D : ℤ) (q : ℕ) : ℝ :=
  (N:ℝ)^2 + lengthQ C D q *
    (((6*(N:ℝ)/W)*(1+Real.log N)+2*(N:ℝ)+N)/((A:ℝ)+1) + (N:ℝ)/((N:ℝ)*W^2))

omit [NeZero q] in
private theorem lengthQ_nonneg {C D : ℤ} (hCD : C ≤ D) :
    0 ≤ lengthQ C D q :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hCD)) (Nat.cast_nonneg _)

theorem root_prefix_error {N W a b A B : ℕ} (hp : PrimitiveMod W a b)
    (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N) (hpos : 0 < N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1)
    {C D : ℤ} (hCD : C ≤ D) (x y : ZMod q) :
    |∑ u ∈ Ioc A B, (rootsAt W a b α β C D x y u-rowMain W α β C D q)| ≤
      prefixBudget N W A C D q := by
  let L := lengthQ C D q
  let R := rootsAt W a b α β C D x y
  let S (u : ℕ) := slice W a b α β u / u
  have hL : 0 ≤ L := lengthQ_nonneg hCD
  have hbn : (B:ℝ) ≤ N := by exact_mod_cast hN
  have hba : (A:ℝ) ≤ B := by exact_mod_cast hAB
  have h₁ : |∑ u ∈ Ioc A B, (R u-L*S u)| ≤ (N:ℝ)^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _u ∈ Ioc A B, (N:ℝ) := by
        apply sum_le_sum
        intro u hu
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
        exact (rootsAt_round W a b α hb hCD x y (by omega : 0 < u)).trans
          (by exact_mod_cast h₂.trans hN)
      _ ≤ (N:ℝ)^2 := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le B A).trans hN)
          (Nat.cast_nonneg _)
  have h₂ := weighted_primitive_euler_error hp hW hAB hN hpos ha hab hb
  have hlog : 0 ≤ 1+Real.log N := by
    linarith [Real.log_nonneg (by exact_mod_cast hpos : (1:ℝ) ≤ N)]
  have hδ : ((B:ℝ)-A)*(β-α) ≤ (N:ℝ) :=
    (mul_le_of_le_one_right (by linarith) (by linarith : β-α ≤ 1)).trans
      ((sub_le_self _ (Nat.cast_nonneg _)).trans hbn)
  have h₃ : |(∑ u ∈ Ioc A B, S u)-((B:ℝ)-A)*(β-α)*eulerDensity W| ≤
      ((6*(N:ℝ)/W)*(1+Real.log N)+2*(N:ℝ)+N)/((A:ℝ)+1) + (N:ℝ)/((N:ℝ)*W^2) := by
    apply h₂.trans
    gcongr
  have h₄ := mul_le_mul_of_nonneg_left h₃ hL
  rw [← abs_of_nonneg hL,← abs_mul] at h₄
  rw [abs_of_nonneg hL] at h₄
  apply le_trans _ ((abs_add_le _ _).trans (add_le_add h₁ h₄))
  apply le_of_eq
  congr 1
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,
      Nat.card_Ioc,Nat.cast_sub hAB]
  unfold R L rowMain
  ring


noncomputable def variationCost (A B : ℕ) (f : ℕ → ℂ) : ℝ :=
  ‖f B‖ + ∑ u ∈ Ico (A+1) B, ‖f u-f (u+1)‖

omit [NeZero q] in
theorem signed_abel_identity {A B : ℕ} (hAB : A ≤ B) (f g : ℕ → ℂ) :
    (∑ u ∈ Ioc A B, f u*g u) =
      f B * (∑ u ∈ Ioc A B, g u) +
      ∑ j ∈ Ico (A+1) B, (f j-f (j+1))*(∑ u ∈ Ioc A j, g u) := by
  induction B,hAB using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn,sum_Ioc_succ_top hn,ih]
    rcases hn.eq_or_lt with h|h
    · subst n; simp
    · rw [sum_Ico_succ_top h]; ring

omit [NeZero q] in
theorem signed_abel {A B : ℕ} (hAB : A ≤ B) (f g : ℕ → ℂ) (E : ℝ)
    (h : ∀ j, A ≤ j → j ≤ B → ‖∑ u ∈ Ioc A j, g u‖ ≤ E) :
    ‖∑ u ∈ Ioc A B, f u*g u‖ ≤ variationCost A B f * E := by
  rw [signed_abel_identity hAB,variationCost,add_mul,Finset.sum_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h B hAB le_rfl) (norm_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u hu
    rw [norm_mul]
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
    exact mul_le_mul_of_nonneg_left (h u (by omega) h₂.le) (norm_nonneg _)


theorem signed_root_error {N W a b A B : ℕ} (hp : PrimitiveMod W a b)
    (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N) (hpos : 0 < N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1)
    {C D : ℤ} (hCD : C ≤ D) (x y : ZMod q) (f : ℕ → ℂ) :
    ‖(∑ u ∈ Ioc A B, f u*(rootsAt W a b α β C D x y u:ℂ))-
      (∑ u ∈ Ioc A B, f u)*(rowMain W α β C D q:ℂ)‖ ≤
      variationCost A B f * prefixBudget N W A C D q := by
  rw [Finset.sum_mul,← sum_sub_distrib]
  simp_rw [← mul_sub,← Complex.ofReal_sub]
  apply signed_abel hAB
  intro j hj hj'
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact root_prefix_error hp hW hj (hj'.trans hN) hpos ha hab hb hCD x y

theorem signed_registerStep_error {N W A B : ℕ} (R : Finset (ZMod W × ZMod W))
    (hp : ∀ t ∈ R, PrimitiveMod W t.1.val t.2.val)
    (hW : 0 < W) (hAB : A ≤ B) (hN : B ≤ N) (hpos : 0 < N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1)
    {C D : ℤ} (hCD : C ≤ D) (x y : ZMod q) (f : ℕ → ℂ) :
    ‖(∑ t ∈ R, ∑ u ∈ Ioc A B, f u*(rootsAt W t.1.val t.2.val α β C D x y u:ℂ))-
      (R.card:ℂ)*((∑ u ∈ Ioc A B, f u)*(rowMain W α β C D q:ℂ))‖ ≤
      (R.card:ℝ)*(variationCost A B f * prefixBudget N W A C D q) := by
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  exact signed_root_error (hp t ht) hW hAB hN hpos ha hab hb hCD x y f

omit [NeZero q] in
private theorem product_coprime {m : ℕ} (P : Finset ℕ) (h : ∀ p ∈ P, m.Coprime p) :
    m.Coprime (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul_right
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

omit [NeZero q] in
theorem det_primitive {a b : ℕ} {x y : ZMod q} (h : (a:ZMod q)*y-(b:ZMod q)*x=1) :
    PrimitiveMod q a b := by
  apply Nat.coprime_of_dvd
  intro p hp hd hq
  have ha := (ZMod.natCast_eq_zero_iff a p).mpr (hd.trans (Nat.gcd_dvd_left _ _))
  have hb := (ZMod.natCast_eq_zero_iff b p).mpr (hd.trans (Nat.gcd_dvd_right _ _))
  have he := congrArg (ZMod.castHom hq (ZMod p)) h
  have : Fact p.Prime := ⟨hp⟩
  simp only [map_sub,map_mul,map_natCast,map_one,ha,hb,zero_mul,sub_zero] at he
  exact zero_ne_one he

omit [NeZero q] in
theorem allowed_primitive {W : ℕ} [NeZero W] {r : ZMod q × ZMod q}
    {F : ∀ p : ℕ, Finset (ZMod p × ZMod p)} {P : Finset ℕ} {x y : ZMod q}
    (hW : W = (∏ p ∈ P, p)*q) (hprime : ∀ p ∈ P, p.Prime)
    (hnz : ∀ p ∈ P, ∀ t ∈ F p, t ≠ (0,0)) (hdet : r.1*y-r.2*x=1)
    (t : ZMod W × ZMod W) (ht : t ∈ allowed r F P W) :
    PrimitiveMod W t.1.val t.2.val := by
  obtain ⟨hr,hF⟩ := (mem_allowed r F t).mp ht
  rw [← hr] at hdet
  have hq : PrimitiveMod q t.1.val t.2.val := det_primitive hdet
  unfold PrimitiveMod
  apply (show (t.1.val.gcd t.2.val).Coprime ((∏ p ∈ P, p)*q) from
      Nat.Coprime.mul_right (product_coprime P ?_) hq).of_dvd_right (dvd_of_eq hW)
  intro p hp
  apply Nat.Coprime.symm
  apply (hprime p hp).coprime_iff_not_dvd.mpr
  intro hd
  apply hnz p hp _ (hF p hp)
  exact Prod.ext ((ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (Nat.gcd_dvd_left _ _)))
    ((ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (Nat.gcd_dvd_right _ _)))



theorem signed_allowed_error {N W A B : ℕ} [NeZero W] (r : ZMod q × ZMod q)
    (F : ∀ p : ℕ, Finset (ZMod p × ZMod p)) (P : Finset ℕ)
    (hW : W = (∏ p ∈ P, p)*q) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime q)
    (hline : ∀ p ∈ P, ∃ i j k l : ZMod p, i*l-j*k=1 ∧
      ∀ t : ZMod p × ZMod p, t ∈ F p ↔ t ≠ (0,0) ∧ t.1*i+t.2*j=0)
    (hAB : A ≤ B) (hN : B ≤ N) (hpos : 0 < N)
    {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1)
    {C D : ℤ} (hCD : C ≤ D) (x y : ZMod q) (hdet : r.1*y-r.2*x=1) (f : ℕ → ℂ) :
    ‖(∑ t ∈ allowed r F P W, ∑ u ∈ Ioc A B, f u*(rootsAt W t.1.val t.2.val α β C D x y u:ℂ))-
      ((∏ p ∈ P, (p-1):ℕ):ℂ)*((∑ u ∈ Ioc A B, f u)*(rowMain W α β C D q:ℂ))‖ ≤
      ((∏ p ∈ P, (p-1):ℕ):ℝ)*(variationCost A B f * prefixBudget N W A C D q) := by
  have hnz : ∀ p ∈ P, ∀ t ∈ F p, t ≠ (0,0) := by
    intro p hp t ht
    obtain ⟨_,_,_,_,_,he⟩ := hline p hp
    exact ((he t).mp ht).1
  rw [← card_allowed_lines r F P hW hprime hcop hline]
  exact signed_registerStep_error _ (allowed_primitive hW hprime hnz hdet)
    (Nat.pos_of_ne_zero (NeZero.ne W)) hAB hN hpos ha hab hb hCD x y f

end SmoothPred.V2.Primitive
end

end


section
open Finset
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2

variable {n R K J P : ℕ}

abbrev CodeType := D5.Code n R K (J+1) P



structure Legal (c : CodeType (n:=n) (R:=R) (K:=K) (J:=J) (P:=P))
    (Bands : Fin K → Set ℕ)
    (Extra : CodeType (n:=n) (R:=R) (K:=K) (J:=J) (P:=P) → Fin n → Prop) : Prop where
  closed : vertex c n = (1,0)
  primitive : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2
  slots : ∀ j, (codeOp c j).Valid Bands
  edge : ∀ j, Extra c j


def codes (Bands : Fin K → Set ℕ)
    (Extra : CodeType (n:=n) (R:=R) (K:=K) (J:=J) (P:=P) → Fin n → Prop) :=
  letI := Classical.decPred fun c => Legal c Bands Extra
  Finset.univ.filter fun c => Legal c Bands Extra

theorem mem_codes (Bands : Fin K → Set ℕ)
    (Extra : CodeType (n:=n) (R:=R) (K:=K) (J:=J) (P:=P) → Fin n → Prop)
    (c : CodeType (n:=n) (R:=R) (K:=K) (J:=J) (P:=P)) :
    c ∈ codes Bands Extra ↔ Legal c Bands Extra := by
  classical
  simp [codes]

def VEdge (B d : ℝ) (c : CodeType (n:=n) (R:=R) (K:=K) (J:=J) (P:=P)) (j : Fin n) :
    Prop :=
  let e := codeOp c j
  ((e.oldProd:ℝ) ∈ Set.Ico B (2*B)) ∧
  ((e.newProd:ℝ) ∈ Set.Ico B (2*B)) ∧
  ((e.sharedProd:ℝ) ∈ Set.Ico d (2*d)) ∧
  e.detCondition (vertex c j.val) (vertex c (j.val+1))



theorem alphabet_occurs (c : Code n R K (J+1) P) (p : ℕ) :
    p ∈ alphabet c ↔ ∃ j ≤ n, p ∈ active c j := by
  constructor
  · intro hp
    rcases mem_union.mp hp with h₀|h₁
    · exact ⟨0,Nat.zero_le _,h₀⟩
    · obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp h₁
      refine ⟨j.val+1,j.isLt,mem_image.mpr ⟨(i,(c.2.2 j i).1),mem_univ _,?_⟩⟩
      simp [listAt,j.isLt]
  · rintro ⟨j,_,hp⟩
    exact active_subset c j hp

theorem alphabet_prime {Bands : Fin K → Set ℕ} {c : Code n R K (J+1) P}
    (hn : 0 < n) (hBand : ∀ i p, p ∈ Bands i → p.Prime)
    (hslots : ∀ j, (codeOp c j).Valid Bands) :
    ∀ p ∈ alphabet c, p.Prime := by
  intro p hp
  rcases mem_union.mp hp with h₀|h₁
  · obtain ⟨⟨i,m⟩,_,rfl⟩ := mem_image.mp h₀
    apply hBand i
    rw [← codeOp_src c ⟨0,hn⟩]
    exact (((codeOp c ⟨0,hn⟩).valid_iff_src Bands).mp (hslots ⟨0,hn⟩) i).2.1 m
  · obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp h₁
    exact hBand i _ ((((codeOp c j).valid_iff_src Bands).mp (hslots j) i).2.2.1)


def rep (c : Code n R K (J+1) P) (p : ℕ) : ℕ :=
  if hp : p ∈ alphabet c then Classical.choose ((alphabet_occurs c p).mp hp) else 0

theorem rep_occurs (c : Code n R K (J+1) P) {p : ℕ} (hp : p ∈ alphabet c) :
    rep c p ≤ n ∧ p ∈ active c (rep c p) := by
  simpa only [rep,dite_eq_left hp] using Classical.choose_spec ((alphabet_occurs c p).mp hp)



def Compatible (c : Code n R K (J+1) P) : Prop :=
  ∀ p ∈ alphabet c, ∀ j ≤ n, p ∈ active c j →
    ((crossV (vertex c (rep c p)) (vertex c j) : ℤ):ZMod p) = 0

def lines (c : Code n R K (J+1) P) (p : ℕ) : Finset (ZMod p × ZMod p) :=
  if hp : p = 0 then ∅ else
    letI : NeZero p := ⟨hp⟩
    V2.lineSet ((vertex c (rep c p)).1 : ZMod p) ((vertex c (rep c p)).2 : ZMod p)

theorem lines_eq {c : Code n R K (J+1) P} (p : ℕ) [NeZero p] :
    lines c p = V2.lineSet ((vertex c (rep c p)).1 : ZMod p) ((vertex c (rep c p)).2 : ZMod p) := by
  simp only [lines,dite_eq_right (NeZero.ne p)]

private theorem primitive_column (z : Point) (hz : IsCoprime z.1 z.2) (p : ℕ) :
    ∃ k l : ZMod p, (z.1:ZMod p)*l-(z.2:ZMod p)*k=1 := by
  obtain ⟨a,b,h⟩ := hz
  refine ⟨-(b:ZMod p),(a:ZMod p),?_⟩
  have hh := congrArg (fun x : ℤ => (x:ZMod p)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_one] at hh
  simpa only [mul_neg,sub_neg_eq_add,mul_comm] using hh

theorem lines_spec {c : Code n R K (J+1) P}
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c, p.Prime) :
    ∀ p ∈ alphabet c, ∃ i j k l : ZMod p, i*l-j*k=1 ∧
      ∀ t : ZMod p × ZMod p, t ∈ lines c p ↔ t ≠ (0,0) ∧ t.1*i+t.2*j=0 := by
  intro p hp
  letI : NeZero p := ⟨(hprime p hp).ne_zero⟩
  let z := vertex c (rep c p)
  rw [lines_eq]
  obtain ⟨k,l,h⟩ := primitive_column z (hprim _ (rep_occurs c hp).1) p
  exact ⟨z.1,z.2,k,l,h,V2.mem_lineSet_iff h⟩


def DividesActive (c : Code n R K (J+1) P) (x y : Point) : Prop :=
  ∀ j ≤ n, ∀ p ∈ active c j, (p:ℤ) ∣ (place x y (vertex c j)).1



theorem compatible_of_dividesActive {c : Code n R K (J+1) P} {x y : Point}
    (hg : unitRow x y) (hDiv : DividesActive c x y) : Compatible c := by
  intro p hp j hj hactive
  obtain ⟨hk,hk'⟩ := rep_occurs c hp
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hDiv _ hk p hk')
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hDiv _ hj p hactive)
  rw [← place_cross hg (vertex c (rep c p)) (vertex c j)]
  simp only [crossV,Int.cast_sub,Int.cast_mul,h1,h2,zero_mul,mul_zero,sub_zero]

private theorem project_int_row {W p : ℕ} [NeZero W] (hpW : p ∣ W) (u c : ℤ) :
    V2.project p ((u:ZMod W),(c:ZMod W)) = ((u:ZMod p),(c:ZMod p)) := by
  have hh (a : ℤ) : (((a:ZMod W).val:ℕ):ZMod p) = (a:ZMod p) := by
    have he := congrArg (ZMod.castHom hpW (ZMod p)) (ZMod.natCast_zmod_val (a:ZMod W))
    simpa only [map_natCast,map_intCast] using he
  exact Prod.ext (hh u) (hh c)

private theorem nonzero_root_row {x y : Point} (hg : unitRow x y)
    {p : ℕ} (hp : 1 < p) : ((x.1:ZMod p),(y.1:ZMod p)) ≠ (0,0) := by
  have : Fact (1 < p) := ⟨hp⟩
  have he := congrArg (fun z : ℤ => (z:ZMod p)) hg
  change (((x.1*y.2-x.2*y.1:ℤ):ZMod p)) = (1:ℤ) at he
  intro hz
  have h1 : (x.1:ZMod p) = 0 := congrArg Prod.fst hz
  have h2 : (y.1:ZMod p) = 0 := congrArg Prod.snd hz
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one, h1,h2,zero_mul,mul_zero,sub_zero] at he
  exact zero_ne_one he

set_option maxHeartbeats 3000000 in



theorem allowed_iff_dividesActive {c : Code n R K (J+1) P}
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hcomp : Compatible c) (hprime : ∀ p ∈ alphabet c, p.Prime)
    {q W : ℕ} [NeZero W] (hW : W = (∏ p ∈ alphabet c, p)*q)
    {x y : Point} (hg : unitRow x y) (S : ZMod q × ZMod q) :
    ((x.1:ZMod W),(y.1:ZMod W)) ∈ V2.allowed S (lines c) (alphabet c) W ↔
      ((x.1:ZMod q),(y.1:ZMod q)) = S ∧ DividesActive c x y := by
  have hqW : q ∣ W := by rw [hW]; exact dvd_mul_left _ _
  have hpW (p : ℕ) (hp : p ∈ alphabet c) : p ∣ W := by
    rw [hW]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) q
  rw [V2.mem_allowed,V2.admissible,project_int_row hqW]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h j hj p hp
    have hpa := active_subset c j hp
    letI : NeZero p := ⟨(hprime p hpa).ne_zero⟩
    have ha := h p hpa
    rw [project_int_row (hpW p hpa),lines_eq] at ha

    let z := vertex c (rep c p)
    let w := vertex c j
    obtain ⟨k,l,hd⟩ := primitive_column z (hprim _ (rep_occurs c hpa).1) p
    have hline := (V2.mem_lineSet_iff hd ((x.1:ZMod p),(y.1:ZMod p))).mp ha
    let A : ZMod p := x.1
    let B : ZMod p := y.1
    have hz : A*(z.1:ZMod p)+B*(z.2:ZMod p)=0 := hline.2
    have hzw : (z.1:ZMod p)*(w.2:ZMod p)-(z.2:ZMod p)*(w.1:ZMod p)=0 := by
      simpa only [crossV,Int.cast_sub,Int.cast_mul] using hcomp p hpa j hj hp
    have hR : A*(w.1:ZMod p)+B*(w.2:ZMod p)=0 := by
      linear_combination (A * k + B * l) * hzw +
        ((w.1:ZMod p)*l-(w.2:ZMod p)*k) * hz -
        (A*(w.1:ZMod p)+B*(w.2:ZMod p)) * hd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [place, Int.cast_add,Int.cast_mul] using hR
  · intro h p hp
    letI : NeZero p := ⟨(hprime p hp).ne_zero⟩
    rw [project_int_row (hpW p hp),lines_eq]
    let z := vertex c (rep c p)
    obtain ⟨k,l,hd⟩ := primitive_column z (hprim _ (rep_occurs c hp).1) p
    refine (V2.mem_lineSet_iff hd _).mpr ⟨nonzero_root_row hg (hprime _ hp).one_lt,?_⟩
    obtain ⟨hj,ha⟩ := rep_occurs c hp
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h _ hj p ha)
    simpa only [place,Int.cast_add,Int.cast_mul] using he

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

namespace SmoothPred.V2.BV

private theorem local_error (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hV : eVariationOn f (Icc a b) ≠ ∞) :
    ‖(b-a) • f b - ∫ t in a..b, f t‖ ≤ (eVariationOn f (Icc a b)).toReal * (b-a) := by
  have hh (t : ℝ) (ht : t ∈ Ι a b) :
      ‖f b - f t‖ ≤ (eVariationOn f (Icc a b)).toReal := by
    rw [Set.uIoc_of_le hab] at ht
    have hv := ENNReal.toReal_mono hV
      (eVariationOn.edist_le f (s := Icc a b) ⟨hab, le_rfl⟩ ⟨ht.1.le,ht.2⟩)
    simpa [edist_dist, dist_nonneg, dist_eq_norm] using hv
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rwa [intervalIntegral.integral_sub intervalIntegrable_const hf,
    intervalIntegral.integral_const, abs_of_nonneg (sub_nonneg.mpr hab)] at h



theorem partition_error (f : ℝ → ℂ) (points : ℕ → ℝ) (hp : Monotone points)
    (n : ℕ) {d : ℝ} (_hd : 0 ≤ d)
    (hmesh : ∀ i < n, points (i+1) - points i ≤ d)
    (hint : IntervalIntegrable f volume (points 0) (points n))
    (hV : eVariationOn f (Icc (points 0) (points n)) ≠ ∞) :
    ‖(∑ i ∈ range n, (points (i+1)-points i) • f (points (i+1))) -
      ∫ t in (points 0)..(points n), f t‖ ≤
      d * (eVariationOn f (Icc (points 0) (points n))).toReal := by
  have hmono (i : ℕ) : points i ≤ points (i+1) := hp (Nat.le_succ _)
  have hsub (i : ℕ) (hi : i < n) :
      Icc (points i) (points (i+1)) ⊆ Icc (points 0) (points n) :=
    Icc_subset_Icc (hp (Nat.zero_le _)) (hp (by omega))
  have hvi (i : ℕ) (hi : i < n) :
      eVariationOn f (Icc (points i) (points (i+1))) ≠ ∞ :=
    ne_top_of_le_ne_top hV (eVariationOn.mono f (hsub i hi))
  have hint' (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (points i) (points (i+1)) := by
    apply hint.mono_set
    simpa only [Set.uIcc_of_le (hmono i),Set.uIcc_of_le (hp (Nat.zero_le n))]
      using hsub i hi
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint',← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range n, ‖(points (i+1)-points i) • f (points (i+1)) -
        ∫ t in (points i)..(points (i+1)), f t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, d * (eVariationOn f (Icc (points i) (points (i+1)))).toReal := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact (local_error f (hmono i) (hint' i hi') (hvi i hi')).trans <| by
        rw [mul_comm d]
        exact mul_le_mul_of_nonneg_left (hmesh i hi') ENNReal.toReal_nonneg
    _ = _ := by
      rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun i hi => hvi i (Finset.mem_range.mp hi)),
        eVariationOn.sum' f hp]


set_option maxHeartbeats 2000000 in



theorem clipped_progression_error (f : ℝ → ℂ) {a b base d M : ℝ} (n : ℕ)
    (hd : 0 < d) (hab : a ≤ b)
    (hbase : base ≤ a) (hstart : a < base + d)
    (hend : base + d*n ≤ b) (htail : b ≤ base + d*(n+1 : ℕ))
    (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ M)
    (hint : IntervalIntegrable f volume a b) (hV : eVariationOn f (Icc a b) ≠ ∞) :
    ‖(d • ∑ i ∈ range n, f (base+d*(i+1 : ℕ))) - ∫ t in a..b, f t‖ ≤
      d * ((eVariationOn f (Icc a b)).toReal + 2*M) := by
  let grid (i : ℕ) : ℝ := base+d*i
  let p (i : ℕ) : ℝ := max a (grid i)
  have hgrid : Monotone grid := fun i j hij =>
    (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hd.le)
  have hp : Monotone p := fun i j hij => max_le_max le_rfl (hgrid hij)
  have hp0 : p 0 = a := by simpa [p,grid] using max_eq_left hbase
  have hpnb : p n ≤ b := max_le hab hend
  have hapn : a ≤ p n := le_max_left _ _
  have hpns : Icc a (p n) ⊆ Icc a b := Icc_subset_Icc le_rfl hpnb
  have hintn : IntervalIntegrable f volume a (p n) := by
    apply hint.mono_set
    simpa only [Set.uIcc_of_le hab, Set.uIcc_of_le hapn] using hpns
  have hintt : IntervalIntegrable f volume (p n) b := by
    apply hint.mono_set
    simpa only [Set.uIcc_of_le hab, Set.uIcc_of_le hpnb] using Icc_subset_Icc hapn (le_refl b)
  have hnext (i : ℕ) : grid (i+1) = grid i + d := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    ring
  have hpnext (i : ℕ) : p (i+1) = grid (i+1) := by
    apply max_eq_right
    have h1 : a ≤ grid 1 := by simpa [grid] using hstart.le
    exact h1.trans (hgrid (Nat.succ_le_succ (Nat.zero_le i)))
  have hwidth (i : ℕ) : p (i+1) - p i ≤ d := by
    rw [hpnext, hnext, sub_le_iff_le_add]
    calc
      grid i+d ≤ p i+d := add_le_add (le_max_right a (grid i)) le_rfl
      _ = d+p i := add_comm _ _
  let Δ (i : ℕ) : ℝ := p (i+1)-p i
  have htp : eVariationOn f (Icc a (p n)) ≠ ∞ :=
    ne_top_of_le_ne_top hV (eVariationOn.mono f hpns)
  have hvle : (eVariationOn f (Icc a (p n))).toReal ≤ (eVariationOn f (Icc a b)).toReal :=
    ENNReal.toReal_mono hV (eVariationOn.mono f hpns)
  have hpart :=
    partition_error f p hp n hd.le (fun i _ => hwidth i)
      (by simpa [hp0] using hintn) (by simpa [hp0] using htp)
  rw [hp0] at hpart
  have htotal (j : ℕ) : (∑ i ∈ range j, Δ i) = p j - a := by
    induction j with
    | zero => simp [hp0]
    | succ j ih =>
      rw [sum_range_succ,ih]
      dsimp [Δ]
      ring
  have hweight : (∑ i ∈ range n, (d-Δ i)) ≤ d := by
    rw [Finset.sum_sub_distrib, htotal, Finset.sum_const, card_range, nsmul_eq_mul]
    have hle : base+d*n ≤ p n := le_max_right a (grid n)
    nlinarith
  have htail' : b - p n ≤ d := by
    have hle : base+d*n ≤ p n := le_max_right a (grid n)
    push_cast at htail
    linarith [mul_add d (n:ℝ) 1]
  have htailnorm : ‖∫ t in (p n)..b, f t‖ ≤ d*M := by
    have hh (t : ℝ) (ht : t ∈ Ι (p n) b) : ‖f t‖ ≤ M := by
      rw [Set.uIoc_of_le hpnb] at ht
      exact hbound t ⟨hapn.trans ht.1.le,ht.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hh
    rw [abs_of_nonneg (sub_nonneg.mpr hpnb)] at h
    exact h.trans (by rw [mul_comm d]; exact mul_le_mul_of_nonneg_left htail' hM)
  have hdiff :
      ‖d • (∑ i ∈ range n, f (grid (i+1))) -
        ∑ i ∈ range n, Δ i • f (p (i+1))‖ ≤ d*M := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [hpnext, ← sub_smul]
    calc
      _ ≤ ∑ i ∈ range n, ‖(d-Δ i) • f (grid (i+1))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range n, (d-Δ i)*M := by
        apply Finset.sum_le_sum
        intro i hi
        have hnon : 0 ≤ d-Δ i := sub_nonneg.mpr (hwidth i)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnon]
        have hg := hbound (grid (i+1)) (by
          rw [← hpnext i]
          exact ⟨le_max_left _ _,(hp (by simpa using Finset.mem_range.mp hi)).trans hpnb⟩)
        exact mul_le_mul_of_nonneg_left hg hnon
      _ ≤ d*M := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hweight hM
  have hs : (∫ t in a..p n, f t) + (∫ t in (p n)..b, f t) = ∫ t in a..b, f t :=
    intervalIntegral.integral_add_adjacent_intervals hintn hintt
  change ‖d • (∑ i ∈ range n, f (grid (i+1))) - ∫ t in a..b, f t‖ ≤ _
  rw [← hs]
  let X := d • (∑ i ∈ range n, f (grid (i+1)))
  let Y := ∑ i ∈ range n, Δ i • f (p (i+1))
  let J := ∫ t in a..p n, f t
  let K := ∫ t in (p n)..b, f t
  change ‖X - (J+K)‖ ≤ _
  rw [show X-(J+K) = (X-Y)+(Y-J)-K by abel]
  calc
    _ ≤ ‖X-Y‖ + ‖Y-J‖ + ‖K‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ d*M + d*(eVariationOn f (Icc a b)).toReal + d*M :=
      (add_le_add) (add_le_add hdiff (hpart.trans (mul_le_mul_of_nonneg_left hvle hd.le))) htailnorm
    _ = _ := by ring




noncomputable def affineGrid (a b o d : ℝ) : Finset ℤ :=
  Finset.Ioc ⌊(a-o)/d⌋ ⌊(b-o)/d⌋

theorem mem_affineGrid {a b o d : ℝ} {j : ℤ} (hd : 0 < d) :
    j ∈ affineGrid a b o d ↔ a < o+d*j ∧ o+d*j ≤ b := by
  unfold affineGrid
  rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hd, le_div_iff₀ hd]
  rw [mul_comm (j : ℝ) d]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem grid_floor {t o d : ℝ} (hd : 0 < d) :
    o+d*⌊(t-o)/d⌋ ≤ t ∧ t < o+d*⌊(t-o)/d⌋+d := by
  have h₁ := (le_div_iff₀ hd).mp (Int.floor_le ((t-o)/d))
  have h₂ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t-o)/d))
  constructor <;> linarith [mul_comm (⌊(t-o)/d⌋ : ℝ) d]

private def shiftIndex (l : ℤ) : ℕ ↪ ℤ where
  toFun i := l+i+1
  inj' := by
    intro i j h
    change l+(i:ℤ)+1 = l+(j:ℤ)+1 at h
    omega

private theorem range_map_shiftIndex {l u : ℤ} (hlu : l ≤ u) :
    (range (u-l).toNat).map (shiftIndex l) = Finset.Ioc l u := by
  have hn : ((u-l).toNat : ℤ) = u-l := Int.toNat_of_nonneg (by omega)
  ext j
  rw [Finset.mem_map, Finset.mem_Ioc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hii := Finset.mem_range.mp hi
    change l < l+(i:ℤ)+1 ∧ l+(i:ℤ)+1 ≤ u
    omega
  · rintro ⟨hjl,hju⟩
    let i := (j-l-1).toNat
    have hi : (i:ℤ) = j-l-1 := Int.toNat_of_nonneg (by omega)
    refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    change l+(i:ℤ)+1 = j
    omega




theorem affine_progression_error (f : ℝ → ℂ) {a b o d M : ℝ}
    (hd : 0 < d) (hab : a ≤ b) (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ M)
    (hint : IntervalIntegrable f volume a b) (hV : eVariationOn f (Icc a b) ≠ ∞) :
    ‖(d • ∑ j ∈ affineGrid a b o d, f (o+d*j)) - ∫ t in a..b, f t‖ ≤
      d * ((eVariationOn f (Icc a b)).toReal + 2*M) := by
  let l : ℤ := ⌊(a-o)/d⌋
  let u : ℤ := ⌊(b-o)/d⌋
  let base := o+d*l
  let n := (u-l).toNat
  have hlu : l ≤ u := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hn : (n : ℤ) = u-l := Int.toNat_of_nonneg (by omega)
  have ha := grid_floor (t := a) (o := o) hd
  have hb := grid_floor (t := b) (o := o) hd
  have hbn : base+d*n = o+d*u := by
    dsimp [base]
    rw [← Int.cast_natCast (R:=ℝ) n, hn, Int.cast_sub]
    ring
  have hbn1 : base+d*(n+1 : ℕ) = o+d*u+d := by
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,← add_assoc,hbn]
  have hh := clipped_progression_error f n hd hab ha.1 ha.2
    (by rw [hbn]; exact hb.1) (by rw [hbn1]; exact hb.2.le) hM hbound hint hV
  have hsum : (∑ j ∈ affineGrid a b o d, f (o+d*j)) =
      ∑ i ∈ range n, f (base+d*(i+1 : ℕ)) := by
    change (∑ j ∈ Finset.Ioc l u, f (o+d*j)) = _
    rw [← range_map_shiftIndex hlu, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    change f (o+d*(l+(i:ℤ)+1 : ℤ)) = f (base+d*(i+1 : ℕ))
    congr 1
    push_cast
    dsimp [base]
    ring
  simpa only [hsum] using hh

end SmoothPred.V2.BV

end


section
open Finset Set MeasureTheory ArithmeticFunction
open scoped BigOperators Interval ENNReal ArithmeticFunction.Moebius

noncomputable section
namespace SmoothPred.V2.BV


def scaledResidues (U a b : ℝ) (m r : ℕ) : Finset ℕ :=
  Primitive.residues m r ⌊U*a⌋₊ ⌊U*b⌋₊

theorem mem_scaledResidues {U a b : ℝ} {m r x : ℕ}
    (hU : 0 < U) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ∈ scaledResidues U a b m r ↔
      U*a < (x:ℝ) ∧ (x:ℝ) ≤ U*b ∧ x ≡ r [MOD m] := by
  have hUa := mul_nonneg hU.le ha
  have hUb := mul_nonneg hU.le (ha.trans hab)
  unfold scaledResidues Primitive.residues
  simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt hUa,
    Nat.le_floor_iff hUb,and_assoc]



theorem scaledResidues_sum_on_affineGrid {U a b : ℝ} {m r : ℕ}
    (hU : 0 < U) (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 < m) (f : ℝ → ℂ) :
    (∑ x ∈ scaledResidues U a b m r, f ((x:ℝ)/U)) =
      ∑ j ∈ affineGrid a b ((r:ℝ)/U) ((m:ℝ)/U),
        f ((r:ℝ)/U+((m:ℝ)/U)*(j:ℝ)) := by
  classical
  let G := affineGrid a b ((r:ℝ)/U) ((m:ℝ)/U)
  let L (j : ℤ) : ℤ := (r:ℤ)+(m:ℤ)*j
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmZ : 0 < (m:ℤ) := by exact_mod_cast hm
  have hUa := mul_nonneg hU.le ha
  have hUb := mul_nonneg hU.le (ha.trans hab)
  have hscaled (j : ℤ) :
      (r:ℝ)/U+((m:ℝ)/U)*(j:ℝ) = ((L j:ℤ):ℝ)/U := by
    push_cast [L]
    ring
  have hwindow (j : ℤ) : j ∈ G ↔ U*a < (L j:ℝ) ∧ (L j:ℝ) ≤ U*b := by
    dsimp only [G]
    rw [mem_affineGrid (div_pos hmR hU), hscaled, lt_div_iff₀ hU, div_le_iff₀ hU]
    rw [mul_comm a U,mul_comm b U]
  have hL (j : ℤ) (hj : j ∈ G) : 0 ≤ L j := by
    have h := (hwindow j).mp hj
    exact_mod_cast hUa.trans h.1.le
  have hx (x : ℕ) : x ∈ scaledResidues U a b m r ↔
      U*a < (x:ℝ) ∧ (x:ℝ) ≤ U*b ∧ x ≡ r [MOD m] := by
    unfold scaledResidues Primitive.residues
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hUa,
      Nat.le_floor_iff hUb, and_assoc]
  symm
  change (∑ j ∈ G, f ((r:ℝ)/U+((m:ℝ)/U)*(j:ℝ))) = _
  apply Finset.sum_bij (fun j _ => (L j).toNat)
  · intro j hj
    have he : ((L j).toNat:ℤ) = L j := Int.toNat_of_nonneg (hL j hj)
    have hf : ((L j).toNat:ℝ) = (L j:ℝ) := by exact_mod_cast he
    refine (hx _).mpr ⟨?_,?_,?_⟩
    · rw [hf]; exact ((hwindow j).mp hj).1
    · rw [hf]; exact ((hwindow j).mp hj).2
    · apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      rw [he]
      refine ⟨-j,?_⟩
      dsimp [L]
      ring
  · intro i hi j hj he
    have he' := congrArg (fun t : ℕ => (t:ℤ)) he
    rw [Int.toNat_of_nonneg (hL i hi),Int.toNat_of_nonneg (hL j hj)] at he'
    exact mul_left_cancel₀ hmZ.ne' (add_left_cancel he')
  · intro x hx'
    obtain ⟨h₁,h₂,h₃⟩ := (hx x).mp hx'
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h₃.symm)
    have hLj : L j = (x:ℤ) := by dsimp [L]; omega
    refine ⟨j,(hwindow j).mpr ?_,?_⟩
    · rw [hLj,Int.cast_natCast]
      exact ⟨h₁,h₂⟩
    · simp [hLj]
  · intro j hj
    have he : ((L j).toNat:ℤ) = L j := Int.toNat_of_nonneg (hL j hj)
    have hf : ((L j).toNat:ℝ) = (L j:ℝ) := by exact_mod_cast he
    rw [hscaled,hf]




theorem normalized_scaledResidues_error {U a b M : ℝ} {m r : ℕ}
    (hU : 0 < U) (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 < m)
    (f : ℝ → ℂ) (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ M)
    (hint : IntervalIntegrable f volume a b)
    (hv : eVariationOn f (Icc a b) ≠ ∞) :
    ‖U⁻¹ • (∑ x ∈ scaledResidues U a b m r, f ((x:ℝ)/U)) -
      ((m:ℝ)⁻¹) • (∫ t in a..b, f t)‖ ≤
      U⁻¹ * ((eVariationOn f (Icc a b)).toReal + 2*M) := by
  rw [scaledResidues_sum_on_affineGrid hU ha hab hm]
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  let S := ∑ j ∈ affineGrid a b ((r:ℝ)/U) ((m:ℝ)/U),
    f ((r:ℝ)/U+((m:ℝ)/U)*(j:ℝ))
  let I := ∫ t in a..b, f t
  have h := affine_progression_error (o := ((r:ℝ)/U)) f
    (div_pos hmR hU) hab hM hbound hint hv
  change ‖((m:ℝ)/U) • S - I‖ ≤ _ at h
  have he : (m:ℝ)⁻¹*((m:ℝ)/U) = U⁻¹ := by field_simp [hmR.ne',hU.ne']
  have hf : (m:ℝ)⁻¹ • (((m:ℝ)/U) • S - I) = U⁻¹ • S - (m:ℝ)⁻¹ • I := by
    rw [smul_sub,smul_smul,he]
  change ‖U⁻¹ • S - (m:ℝ)⁻¹ • I‖ ≤ _
  rw [← hf,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hmR)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hmR.le)).trans
    (by rw [← mul_assoc,he])





theorem primitive_rho_endpoints (u W a b : ℕ) (hu : 1 < u) (f : ℕ → ℂ) :
    (∑ c ∈ Ico 0 u, if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c then f c else 0) =
      ∑ c ∈ Ioc 0 u, if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c then f c else 0 := by
  classical
  have hl : Finset.Ico 0 u = insert 0 (Finset.Ioo 0 u) := by
    ext c; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hr : Finset.Ioc 0 u = insert u (Finset.Ioo 0 u) := by
    ext c; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hl' : 0 ∉ Finset.Ioo 0 u := by simp
  have hr' : u ∉ Finset.Ioo 0 u := by simp
  have hc0 : ¬ u.Coprime 0 := by
    simpa using (Nat.ne_of_gt hu)
  have hcu : ¬ u.Coprime u := by
    simpa using (Nat.ne_of_gt hu)
  rw [hl,hr,Finset.sum_insert hl',Finset.sum_insert hr']
  simp [hc0,hcu]




theorem complex_mobius_inversion {N W a b : ℕ} (hp : Primitive.PrimitiveMod W a b)
    (X : Finset ℕ) (Y : ℕ → Finset ℕ) (hX : ∀ u ∈ X, 0 < u ∧ u ≤ N)
    (f : ℕ → ℕ → ℂ) :
    (∑ u ∈ X, ∑ c ∈ Y u, if u ≡ a [MOD W] ∧ c ≡ b [MOD W] ∧ u.Coprime c
      then f u c else 0) =
    ∑ l ∈ Primitive.moduli N W, ((μ l : ℝ)) •
      ∑ u ∈ X, ∑ c ∈ Y u, if u ≡ Primitive.liftResidue l W a [MOD l*W] ∧
        c ≡ Primitive.liftResidue l W b [MOD l*W] then f u c else 0 := by
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, apply_ite, Complex.zero_re] using
      Primitive.inversion hp X Y hX (fun u c => (f u c).re)
  · simpa only [Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, apply_ite, Complex.zero_im] using
      Primitive.inversion hp X Y hX (fun u c => (f u c).im)

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory ArithmeticFunction
open scoped BigOperators Interval ENNReal ArithmeticFunction.Moebius

noncomputable section
namespace SmoothPred.V2.BV


def rhoMean (F : ℝ → ℝ → ℂ) (s : ℝ) : ℂ := ∫ ρ in (0:ℝ)..1, F s ρ

def bvCost (f : ℝ → ℂ) (a b M : ℝ) : ℝ :=
  (eVariationOn f (Icc a b)).toReal + 2*M



def planarSample (U a b : ℝ) (m r₁ r₂ : ℕ) (F : ℝ → ℝ → ℂ) : ℂ :=
  U⁻¹ • ∑ u ∈ scaledResidues U a b m r₁,
    ((u:ℝ)⁻¹) • ∑ c ∈ Primitive.residues m r₂ 0 u, F ((u:ℝ)/U) ((c:ℝ)/u)




theorem planarSample_error {U a b Mρ Ms : ℝ} {m r₁ r₂ : ℕ}
    (hU : 0 < U) (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 < m)
    (F : ℝ → ℝ → ℂ) (hMρ : 0 ≤ Mρ) (hMs : 0 ≤ Ms)
    (hρbound : ∀ u ∈ scaledResidues U a b m r₁, ∀ ρ ∈ Icc (0:ℝ) 1,
      ‖F ((u:ℝ)/U) ρ‖ ≤ Mρ)
    (hρint : ∀ u ∈ scaledResidues U a b m r₁,
      IntervalIntegrable (F ((u:ℝ)/U)) volume 0 1)
    (hρbv : ∀ u ∈ scaledResidues U a b m r₁,
      eVariationOn (F ((u:ℝ)/U)) (Icc (0:ℝ) 1) ≠ ∞)
    (hsbound : ∀ s ∈ Icc a b, ‖rhoMean F s‖ ≤ Ms)
    (hsint : IntervalIntegrable (rhoMean F) volume a b)
    (hsbv : eVariationOn (rhoMean F) (Icc a b) ≠ ∞) :
    ‖planarSample U a b m r₁ r₂ F -
      ((m:ℝ)⁻¹*(m:ℝ)⁻¹) • (∫ s in a..b, rhoMean F s)‖ ≤
      U⁻¹ * (∑ u ∈ scaledResidues U a b m r₁,
        (u:ℝ)⁻¹ * bvCost (F ((u:ℝ)/U)) 0 1 Mρ) +
      U⁻¹*(m:ℝ)⁻¹ * bvCost (rhoMean F) a b Ms := by
  let S := scaledResidues U a b m r₁
  let Fsum (u : ℕ) := (u:ℝ)⁻¹ • ∑ c ∈ Primitive.residues m r₂ 0 u,
    F ((u:ℝ)/U) ((c:ℝ)/u)
  let Fscaled (u : ℕ) := (m:ℝ)⁻¹ • rhoMean F ((u:ℝ)/U)
  let I := ∫ s in a..b, rhoMean F s
  let X := U⁻¹ • ∑ u ∈ S, Fsum u
  let Y := U⁻¹ • ∑ u ∈ S, Fscaled u
  let Z := ((m:ℝ)⁻¹*(m:ℝ)⁻¹) • I
  change ‖X-Z‖ ≤ _
  have hrow (u : ℕ) (hu : u ∈ S) :
      ‖Fsum u - Fscaled u‖ ≤ (u:ℝ)⁻¹ * bvCost (F ((u:ℝ)/U)) 0 1 Mρ := by
    have hu₁ : 0 < (u:ℝ) :=
      (mul_nonneg hU.le ha).trans_lt ((mem_scaledResidues hU ha hab).mp hu).1
    have hh := normalized_scaledResidues_error (r := r₂) hu₁
      (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 1) hm
      (F ((u:ℝ)/U)) hMρ (hρbound u hu) (hρint u hu) (hρbv u hu)
    simpa [Fsum,Fscaled,rhoMean,bvCost,scaledResidues] using hh
  have hXY : ‖X-Y‖ ≤ U⁻¹ * (∑ u ∈ S,
      (u:ℝ)⁻¹ * bvCost (F ((u:ℝ)/U)) 0 1 Mρ) := by
    change ‖U⁻¹ • (∑ u ∈ S, Fsum u)-U⁻¹ • (∑ u ∈ S, Fscaled u)‖ ≤ _
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hU)]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum hrow)) (inv_nonneg.mpr hU.le)
  have hY : Y = (m:ℝ)⁻¹ • (U⁻¹ • ∑ u ∈ S, rhoMean F ((u:ℝ)/U)) := by
    unfold Y Fscaled
    rw [← Finset.smul_sum,smul_smul,smul_smul,mul_comm U⁻¹]
  have hYZ : ‖Y-Z‖ ≤ U⁻¹*(m:ℝ)⁻¹ * bvCost (rhoMean F) a b Ms := by
    have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
    have hh := normalized_scaledResidues_error (r := r₁) hU ha hab hm (rhoMean F)
      hMs hsbound hsint hsbv
    change ‖U⁻¹ • (∑ u ∈ S, rhoMean F ((u:ℝ)/U)) - (m:ℝ)⁻¹ • I‖ ≤
      U⁻¹ * bvCost (rhoMean F) a b Ms at hh
    rw [hY]
    unfold Z
    rw [← smul_smul, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hmR)]
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hmR.le)).trans (le_of_eq (by ring))
  rw [show X-Z = (X-Y)+(Y-Z) by abel]
  exact (norm_add_le _ _).trans (add_le_add hXY hYZ)


theorem scaledResidues_card_le {U a b : ℝ} {m r : ℕ}
    (hU : 0 < U) (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 < m) :
    ((scaledResidues U a b m r).card:ℝ) ≤ U*(b-a)/(m:ℝ)+2 := by
  let A := ⌊U*a⌋₊
  let B := ⌊U*b⌋₊
  have hAB : A ≤ B := Nat.floor_mono (mul_le_mul_of_nonneg_left hab hU.le)
  have hcount := (abs_le.mp (Primitive.residues_error hm r hAB)).2
  have hA := Nat.lt_floor_add_one (U*a)
  have hB := Nat.floor_le (mul_nonneg hU.le (ha.trans hab))
  have hlen : (B:ℝ) - A ≤ U*(b-a)+1 := by
    change (⌊U*b⌋₊:ℝ)-⌊U*a⌋₊ ≤ _
    linarith [mul_sub U b a]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1
  change ((Primitive.residues m r A B).card:ℝ) ≤ _
  calc
    _ ≤ ((B:ℝ)-A)/m+1 := by linarith
    _ ≤ (U*(b-a)+1)/m+1 := add_le_add (div_le_div_of_nonneg_right hlen hm0.le) le_rfl
    _ ≤ _ := by
      rw [add_div]
      have h1 := (div_le_one hm0).mpr hm1
      linarith


theorem scaledResidues_inverse_sum {U a b : ℝ} {m r : ℕ}
    (hU : 0 < U) (ha : 1 ≤ a) (hab : a ≤ b) (hm : 0 < m) :
    (∑ u ∈ scaledResidues U a b m r, (u:ℝ)⁻¹) ≤
      (U*(b-a)/(m:ℝ)+2)*U⁻¹ := by
  have h0 : 0 ≤ a := zero_le_one.trans ha
  calc
    _ ≤ ∑ _u ∈ scaledResidues U a b m r, U⁻¹ := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' := (mem_scaledResidues hU h0 hab).mp hu
      have hlow : U ≤ (u:ℝ) := by
        have hh := mul_le_mul_of_nonneg_left ha hU.le
        rw [mul_one] at hh
        exact hh.trans hu'.1.le
      simpa only [one_div] using one_div_le_one_div_of_le hU hlow
    _ = ((scaledResidues U a b m r).card:ℝ)*U⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (scaledResidues_card_le hU h0 hab hm) (inv_nonneg.mpr hU.le)

end SmoothPred.V2.BV
end

end
