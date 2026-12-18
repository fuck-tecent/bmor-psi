import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.PreGate
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.WindowScreen

/- Adapted from @zhengjieji, Seven, 30 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- GatePush
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open scoped BigOperators
open Fifteen.ConeSelection

namespace Gate
variable {m T h n N : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
  (q : ConeSelection m z ε δ c C T h S) (i j k : Fin 5)

def shiftAvg (n : ℕ) (x : Γ n) :=
  𝔼 u ∈ unitPool m T, q.F n k (x + gridMap n (displacement z (positions realPeriod) i j u))

lemma source_nn (n : ℕ) (x : Γ n) : 0 ≤ q.F n k x := by
  apply sum_nonneg
  intro y _
  simp only [P,latticeWeight]
  split_ifs <;> norm_num

lemma shift_nn (n : ℕ) (x : Γ n) : 0 ≤ shiftAvg q i j k n x :=
  expect_nonneg fun _ _ => source_nn q k n _

variable [Fintype (Γ n)] [Fintype (Γ N)]

omit [Fintype (Γ N)] in
lemma shift_mass (n : ℕ) [Fintype (Γ n)] :
    ∑ x, shiftAvg q i j k n x ≤ totalMass (q.F n) := by
  have he (d : Γ n) : ∑ x, q.F n k (x+d) = ∑ x, q.F n k x :=
    Equiv.sum_comp (Equiv.addRight d) (q.F n k)
  simp only [shiftAvg]
  rw [← expect_sum_comm]
  simp_rw [he]
  have h : (unitPool m T).Nonempty := by
    refine ⟨_,mem_image.mpr ⟨(0,0),?_,rfl⟩⟩
    simp [unitSquare,mem_unitIndices]
  rw [expect_const h]
  exact single_le_sum (f:=fun l => ∑ x, q.F n l x)
    (fun l _ => sum_nonneg fun x _ => source_nn q l n x) (mem_univ k)

omit [Fintype (Γ N)] in
lemma shift_pay (d : O) (a : Γ n → ℝ) :
    ∑ x, q.F n k (x+gridMap n d) * a x =
      ∑ y ∈ q.cell, q.P k y * a (gridMap n (y-d)) := by
  simp only [F,liftWeights,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul,zero_mul,← sub_eq_iff_eq_add,map_sub,sum_ite_eq,mem_univ,ite_true]

lemma shift_down (hl : principalGrid N ≤ principalGrid n) (a : Γ n → ℝ) :
    ∑ x, shiftAvg q i j k N x * a (gridDown hl x) =
    ∑ x, shiftAvg q i j k n x * a x := by
  simp only [shiftAvg,expect_mul]
  rw [← expect_sum_comm,← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [shift_pay q k _ (fun x => a (gridDown hl x)),shift_pay]
  simp_rw [gridDown_mk]

lemma shift_le (hl : principalGrid N ≤ principalGrid n) (x : Γ N) :
    shiftAvg q i j k N x ≤ shiftAvg q i j k n (gridDown hl x) := by
  have h := shift_down q i j k hl (fun y => if y = gridDown hl x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  rw [← h]
  exact le_trans (le_of_eq (ite_eq_left (rfl : gridDown hl x = gridDown hl x)).symm)
    (single_le_sum (f:=fun y => if gridDown hl y = gridDown hl x then shiftAvg q i j k N y else 0)
      (fun y _ => by split; exact shift_nn q i j k N y; exact le_rfl) (mem_univ x))

lemma shift_fourth (hl : principalGrid N ≤ principalGrid n) :
    (∑ x, (shiftAvg q i j k N x)^4) ≤ ∑ x, (shiftAvg q i j k n x)^4 := by
  apply le_trans _ ((shift_down q i j k hl (fun y => (shiftAvg q i j k n y)^3)).trans
    (sum_congr rfl fun _ _ => (pow_succ' _ 3).symm)).le
  refine sum_le_sum fun x _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shift_nn q i j k N x)
    (shift_le q i j k hl x) _) (shift_nn q i j k N x)

end Gate

end Aux
end
end Fifteen
end

-- GateBand
section
open scoped Classical
open Finset Filter
namespace Fifteen
noncomputable section
namespace Aux

open scoped ComplexConjugate
namespace Gate

variable {G : Type} [AddCommGroup G] {π : O →+ G} {Δ : AddSubgroup O}
  {B b : ℝ} {x : AddChar G ℂ → ℝ}

def modify (n r : ℕ) (c x : ℝ) :=
  ∑ i ∈ range (n+1), if c*n ≤ i then x^(i-r)*(1-x)^(n-i)*(n.choose i:ℝ) else 0

lemma modify_zero (n : ℕ) (c x : ℝ) : modify n 0 c x = area n c x := by
  simp [modify,area,term]

lemma modify_one {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    modify n 1 c x * x = area n c x := by
  rw [modify,area,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c*n ≤ i
  · have hi := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) h)
    rw [if_pos h,if_pos h,term,show x^i = x^(i-1)*x by
      rw [← pow_succ,Nat.sub_add_cancel hi]]
    ring
  · rw [if_neg h,if_neg h,zero_mul]

lemma band_modify (hB : 0 ≤ B) (hx : Band π Δ B 1 (fun χ => (x χ : ℂ)))
    (n r : ℕ) (c : ℝ) :
    Band π Δ (n*B) (3^n) (fun χ => (modify n r c (x χ) : ℂ)) := by
  have hy : Band π Δ B 2 (fun χ => ((1-x χ : ℝ) : ℂ)) := by
    have he := (Band.const π Δ 1).add (hx.smul (-1))
    simpa [max_eq_right hB,sub_eq_add_neg,one_add_one_eq_two] using he
  let l (i : ℕ) := (1:ℝ)^i * 2^(n-i) * (n.choose i:ℝ)
  have hl : (3:ℝ)^n = ∑ i ∈ range (n+1), l i := by
    rw [show (3:ℝ)=1+2 by norm_num,add_pow]
  rw [hl]
  simp only [modify,Complex.ofReal_sum]
  apply Band.sum _ (by positivity)
  intro i hi
  have hn : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases h : c*n ≤ i
  · have he := ((hx.pow (i-r)).mul (hy.pow (n-i))).smul (n.choose i:ℂ)
    have hb : ((i-r:ℕ):ℝ)*B + ((n-i:ℕ):ℝ)*B ≤ n*B := by
      rw [← add_mul,← Nat.cast_add]
      gcongr
      omega
    have ht := he.mono hb (M:=l i) (by simp [l,mul_comm])
    simpa only [if_pos h,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      mul_comm (n.choose i:ℂ)] using ht
  · simpa only [if_neg h,Complex.ofReal_zero] using
      (Band.const π Δ 0).mono (show 0 ≤ (n:ℝ)*B by positivity)
        (show ‖(0:ℂ)‖ ≤ l i by rw [norm_zero]; unfold l; positivity)

def degree (b : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), rounds b i

def tap (b x : ℝ) (j : ℕ) :=
  ∏ i ∈ range (j+1), modify (rounds b i) (if i=0 then 1 else 0) (cut b i) x

lemma tap_eq (hb : 0 < b) (x : ℝ) (j : ℕ) :
    tap b x j * x = approx b x j := by
  induction j with
  | zero =>
    simpa [tap,approx,piece] using modify_one (rounds_pos hb 0) (cut_pos hb 0) x
  | succ j ih =>
    rw [tap,prod_range_succ,mul_right_comm,approx_step]
    rw [← tap,ih,if_neg (Nat.succ_ne_zero _),modify_zero]
    rfl

lemma band_tap (hB : 0 ≤ B) (hx : Band π Δ B 1 (fun χ => (x χ : ℂ)))
    (b : ℝ) (j : ℕ) :
    Band π Δ (degree b j * B) (3^degree b j) (fun χ => (tap b (x χ) j : ℂ)) := by
  simp only [degree,Nat.cast_sum,sum_mul,← Finset.prod_pow_eq_pow_sum,tap,Complex.ofReal_prod]
  apply Band.prod
  exact fun i _ => band_modify hB hx _ _ _

lemma band_approx [Fintype G] (hB : 0 ≤ B) {A : AddChar G ℂ → ℂ} (ha : Band π Δ B 1 A)
    (hb : 0 < b) (j : ℕ) :
    ∃ ψ : AddChar G ℂ → ℂ, Band π Δ (degree b j * (B+B)+B) (3^degree b j) ψ ∧
      ∀ χ, (approx b (‖A χ‖^2) j:ℂ) = ψ χ * conj (A χ) := by
  have hx : Band π Δ (B+B) 1 (fun χ => ((‖A χ‖^2:ℝ) : ℂ)) := by
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_one] using ha.mul ha.conjBand
  have he := (band_tap (add_nonneg hB hB) hx b j).mul ha
  rw [mul_one] at he
  refine ⟨_,he,fun χ => ?_⟩
  rw [← tap_eq hb,Complex.ofReal_mul]
  simp only [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Gate

end Aux
end
end Fifteen
end

-- GateNorm
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open scoped BigOperators ComplexConjugate
open Fifteen.ConeSelection
namespace Gate

variable {m T h n : ℕ} {z : O} {ε δ c C b t : ℝ} {S : Finset ℕ}
  (q : ConeSelection m z ε δ c C T h S) (i j k : Fin 5) [Fintype (Γ n)]

def symbol (m T n : ℕ) (z : O) (i j : Fin 5) (χ : AddChar (Γ n) ℂ) :=
  edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m T) χ i j

lemma pool_ne (m T : ℕ) : (unitPool m T).Nonempty := by
  refine ⟨_,mem_image.mpr ⟨(0,0),?_,rfl⟩⟩
  simp [unitSquare,mem_unitIndices]

lemma symbol_le (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ‖symbol m T n z i j χ‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  exact expect_le (pool_ne _ _) fun _ _ => (AddChar.norm_apply _ _).le

lemma symbol_unit (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ‖symbol m T n z i j χ‖^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (symbol_le i j m T z χ)⟩

def shifted (n : ℕ) (x : Γ n) := (shiftAvg q i j k n x : ℂ)

lemma shifted_transform (χ : AddChar (Γ n) ℂ) :
    fiberFourier (shifted q i j k n) χ =
      conj (symbol m T n z i j χ) * realTransform (q.F n k) χ := by
  have he (f : O → ℂ) : conj (𝔼 u ∈ unitPool m T, f u) =
      𝔼 u ∈ unitPool m T, conj (f u) := by
    simp [expect_eq_sum_div_card,map_sum]
  simp only [fiberFourier,shifted,shiftAvg,Complex.ofReal_expect,expect_mul,
    symbol,edgeSymbol,he]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  let d := gridMap n (displacement z (positions realPeriod) i j u)
  rw [realTransform,fiberFourier,mul_sum,← Equiv.sum_comp (Equiv.addRight d)
    (fun x => conj (χ d)*((q.F n k x:ℂ)*χ x))]
  refine sum_congr rfl fun x _ => ?_
  change (q.F n k (x+d):ℂ)*χ x = conj (χ d)*((q.F n k (x+d):ℂ)*χ (x+d))
  rw [← AddChar.inv_apply_eq_conj,AddChar.map_add_eq_mul]
  have hu : χ d ≠ 0 := by
    intro hh
    simpa [hh] using AddChar.norm_apply χ d
  field_simp

lemma shifted_second {D : ℝ} (hp : 0 < q.density)
    (hd : (∑ x, shiftAvg q i j k n x ^ 4) ≤ D * totalMass (q.F n) * q.density^3) :
    (∑ x, ‖shifted q i j k n x‖^2) ≤ (1+D)*totalMass (q.F n)*q.density := by
  let p := q.density
  have he (x : Γ n) : ‖shifted q i j k n x‖^2 * p^2 ≤
      shiftAvg q i j k n x * p^3 + shiftAvg q i j k n x ^ 4 := by
    let u := shiftAvg q i j k n x
    have hu : 0 ≤ u := shift_nn q i j k n x
    rw [shifted,Complex.norm_real,Real.norm_of_nonneg hu]
    rcases le_total u p with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact (show u^2*p^2 = u*p^2*u by ring).trans_le
        ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u*p^2)).trans_eq (by unfold u; ring))
    · apply le_add_of_nonneg_of_le (mul_nonneg hu (pow_nonneg hp.le 3))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2)
        (sq_nonneg u)).trans_eq (by unfold u; ring)
  have h₁ := sum_le_sum (s:=univ) fun x _ => he x
  rw [← sum_mul,sum_add_distrib,← sum_mul] at h₁
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_right (shift_mass q i j k n)
    (pow_nonneg hp.le 3)) hd).trans_eq (by ring))

lemma shifted_fourth (n : ℕ) [Fintype (Γ n)] :
    (∑ x, ‖shifted q i j k n x‖^4) = ∑ x, shiftAvg q i j k n x ^ 4 := by
  simp only [shifted,Complex.norm_real,Real.norm_of_nonneg (shift_nn q i j k n _)]

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma compare (f g : G → ℂ) {E : ℝ} (h : ∀ χ, ‖fiberFourier f χ‖ ≤ E*‖fiberFourier g χ‖) :
    ∑ x, ‖f x‖^2 ≤ E^2 * ∑ x, ‖g x‖^2 := by
  rw [← fiber_fourier_parseval,← fiber_fourier_parseval,mul_expect]
  exact expect_le_expect fun χ _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (h χ) 2).trans_eq (mul_pow _ _ _)

lemma fourier_sub (f g : G → ℂ) (χ : AddChar G ℂ) :
    fiberFourier (fun x => f x-g x) χ = fiberFourier f χ - fiberFourier g χ := by
  simp [fiberFourier,sub_mul,sum_sub_distrib]


variable (s : FiberShell m z ε δ c C t) {a : ℝ}

lemma params (ha : 0 < a) (hu : a ≤ 1) (χ : AddChar (Γ n) ℂ) :
    Parameters (a^2/4) (‖symbol m (scaleT t) n z i j χ‖^2) := by
  refine ⟨by positivity,?_,symbol_unit i j _ _ _ _⟩
  linarith only [pow_le_one₀ ha.le hu (n:=2)]

lemma edge (ha : 0 < a) (hu : a ≤ 1) (hij : i ≠ j) :
    Window.OnEdges n m (scaleT t) z (a/4) (auxGate s n i j k a) := by
  intro χ hχ
  refine ⟨i,j,hij,?_⟩
  rw [auxGate,wedge_fourier_inv,← symbol] at hχ
  by_contra! hl
  have hh : ‖symbol m (scaleT t) n z i j χ‖^2 ≤ a^2/4 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hl.le 2).trans_eq
    ring
  exact hχ (by rw [show gate _ _ = 0 from (params (m:=m) (z:=z) (t:=t) i j ha hu χ).below hh,
    Complex.ofReal_zero,zero_mul])

def trial (n : ℕ) [Fintype (Γ n)] (a : ℝ) (l : ℕ) : Γ n → ℂ :=
  wedgeInv fun χ => (approx (a^2/4) (‖symbol m (scaleT t) n z i j χ‖^2) (l+1) : ℂ)
    * realTransform (s.F n k) χ

lemma energy (ha : 0 < a) (hu : a ≤ 1) :
    ∑ x, ‖auxGate s n i j k a x‖^2 ≤
    (rounds (a^2/4) 0:ℝ)^2 * ∑ x, ‖shifted s i j k n x‖^2 := by
  apply compare
  intro χ
  rw [auxGate,wedge_fourier_inv,shifted_transform,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_conj,← mul_assoc,← symbol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p := params (m:=m) (z:=z) (t:=t) i j ha hu χ
  rw [Real.norm_of_nonneg p.bounds.1]
  exact ((p.gate_le 0).trans p.first).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le i j _ _ _ _))
    (Nat.cast_nonneg _))

lemma distance (ha : 0 < a) (hu : a ≤ 1) (l : ℕ) :
    ∑ x, ‖auxGate s n i j k a x - trial i j k s n a l x‖^2 ≤
    (rounds (a^2/4) 0 * exp (-(l:ℝ)))^2 * ∑ x, ‖shifted s i j k n x‖^2 := by
  refine compare (fun x => auxGate s n i j k a x - trial i j k s n a l x)
    (shifted s i j k n) (fun χ => ?_)
  rw [fourier_sub,auxGate,trial,wedge_fourier_inv,wedge_fourier_inv,shifted_transform,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm,Complex.norm_conj,← mul_assoc,← symbol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p := params (m:=m) (z:=z) (t:=t) i j ha hu χ
  exact (p.err l).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le i j _ _ _ _))
    (by positivity))


end Gate

end Aux
end
end Fifteen
end

-- GateLocal
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open scoped BigOperators ComplexConjugate
open Fifteen.ConeSelection CMGold Fifteen.WedgeGrid
namespace Gate

variable {m n : ℕ} {z : O} {ε δ c C t a B : ℝ} (q : FiberShell m z ε δ c C t)
  (i j k : Fin 5) [Fintype (Γ n)]

omit [Fintype (Γ n)] in
lemma symbol_band (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B) :
    Band (gridMap n) q.lattice B 1 (symbol m (scaleT t) n z i j) := by
  apply Band.avg (unitPool m (scaleT t)) (pool_ne _ _) hb
    (u:=fun u χ => χ (gridMap n (displacement z (positions realPeriod) i j u)))
  intro u hu
  refine Band.char _ _ _ (unitPool_lattice (splitTuple q.φ) m (scaleT t) z _
    starO_position i j u hu) ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  exact h ⟨(i,j),hij⟩ ⟨v,hv⟩

lemma trial_band (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (ha : 0 < a) (l : ℕ) :
    ∃ ψ : AddChar (Γ n) ℂ → ℂ,
      Band (gridMap n) q.lattice (degree (a^2/4) (l+1)*(B+B)+B) (3^degree (a^2/4) (l+1)) ψ ∧
      trial i j k q n a l = wedgeInv (fun χ => ψ χ * fiberFourier (shifted q i j k n) χ) := by
  obtain ⟨ψ,hψ,he⟩ := band_approx hb (symbol_band (n:=n) q i j hij hb h)
    (show 0 < a^2/4 by positivity) (l+1)
  refine ⟨ψ,hψ,?_⟩
  simp only [trial,he,shifted_transform,mul_assoc]

lemma trial_small (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (ha : 0 < a) (l : ℕ)
    (hs : degree (a^2/4) (l+1)*(B+B) + B + B ≤ (inner t:ℝ)/2) :
    ∀ x ∉ q.selCenters (inner t) n, ∀ y ∈ q.lattice, ht y ≤ (inner t:ℝ)/2 →
      trial i j k q n a l (x+gridMap n y) = 0 := by
  obtain ⟨ψ,hψ,he⟩ := trial_band (n:=n) q i j k hij hb h ha l
  intro x hx y hy hy'
  rw [he]
  apply hψ.vanish
  intro v hv hv'
  rw [shifted,shiftAvg]
  apply Complex.ofReal_eq_zero.mpr
  refine expect_eq_zero fun u hu => ?_
  let d := displacement z (positions realPeriod) i j u
  have hd : d ∈ q.lattice :=
    unitPool_lattice (splitTuple q.φ) m (scaleT t) z _ starO_position i j u hu
  have hd' : ht d ≤ B := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact h ⟨(i,j),hij⟩ ⟨r,hr⟩
  have hsize : ht (y + -v + d) ≤ inner t := by
    apply (ht_add_le _ _).trans
    have h₁ := ht_add_le y (-v)
    rw [ht_neg] at h₁
    linarith only [hy',hv',hd',hs,h₁]
  have hz := q.sel_outside k x hx hsize (q.lattice.add_mem (q.lattice.add_mem hy
    (q.lattice.neg_mem hv)) hd)
  simpa only [map_add,map_neg,sub_eq_add_neg,add_assoc,d] using hz

end Gate

end Aux
end
end Fifteen
end

-- GatePrice
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.WedgeGrid CMGold Fifteen.ConeSelection
namespace Gate

variable {w : ℕ} {a : ℝ}

lemma ceil_price {x y : ℝ} (h : 0 ≤ x) (h' : x + 1 ≤ y) : (⌈x⌉₊:ℝ) ≤ y :=
  (Nat.ceil_lt_add_one h).le.trans h'

lemma round_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a)
    {i : ℕ} (hi : i ≤ w+1) :
    (rounds (a^2/4) i : ℝ) ≤ (w:ℝ)^15 := by
  have hw' : 0 < (w:ℝ) := by linarith
  have ha' : 0 < a := (by positivity : 0 < 1/(w:ℝ)).trans_le ha
  have hi' : (i:ℝ)+2 ≤ 2*w := by
    have hh : (i:ℝ) ≤ w+1 := by exact_mod_cast hi
    linarith
  have hw₁ : (1:ℝ) ≤ w := by linarith
  have hp : 1 ≤ a*w := (div_le_iff₀ hw').mp ha
  apply ceil_price (by unfold pad; positivity)
  have h₁ : 16*((i:ℝ)+2)/pad (a^2/4) i^2 =
      16384*((i:ℝ)+2)^5 / a^4 := by
    unfold pad
    field_simp
    ring
  rw [h₁]
  have h₂ : 1/a^4 ≤ (w:ℝ)^4 := by
    rw [div_le_iff₀ (by positivity),← mul_pow,mul_comm]
    exact one_le_pow₀ hp
  have h₃ : 524289 ≤ (w:ℝ)^6 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 6)
  rw [div_eq_mul_one_div]
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi' 5) (by norm_num : (0:ℝ) ≤ 16384))
    h₂ (by positivity) (by positivity)) (one_le_pow₀ (n:=9) hw₁)).trans
  convert mul_le_mul_of_nonneg_right h₃ (pow_nonneg hw'.le 9) using 1 <;> ring

lemma degree_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) :
    (degree (a^2/4) (w+1):ℝ) ≤ (w:ℝ)^17 := by
  rw [degree,Nat.cast_sum]
  apply (sum_le_sum (s:=range (w+1+1)) fun i hi =>
    round_price hw ha (Nat.le_of_lt_succ (mem_range.mp hi))).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have h : (w:ℝ)+1+1 ≤ (w:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (w:ℝ)^15)).trans_eq (by ring)

lemma height_price {B r : ℝ} (hb : 0 ≤ B) (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a)
    (hr : (w:ℝ) ≤ r) :
    degree (a^2/4) (w+1)*(B+B) + B + B ≤ r^126*B := by
  have h : (1:ℝ) ≤ w := by linarith
  have h₁ : (w:ℝ)^18 ≤ r^126 :=
    (pow_le_pow_right₀ h (by decide : 18 ≤ 126)).trans (pow_le_pow_left₀ (by positivity) hr 126)
  have h₂ : 2*(degree (a^2/4) (w+1):ℝ) + 2 ≤ r^126 := by
    apply le_trans _ h₁
    rw [pow_succ (w:ℝ) 17]
    linarith only [degree_price hw ha,one_le_pow₀ (n:=17) h,
      mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (w:ℝ)^17 by positivity)]
  exact le_trans (le_of_eq (by ring : _ = (2*(degree (a^2/4) (w+1):ℝ)+2)*B))
    (mul_le_mul_of_nonneg_right h₂ hb)


lemma coeff_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) :
    ((3:ℝ)^degree (a^2/4) (w+1))^4 ≤ exp ((w:ℝ)^19) := by
  have ht : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ht
    (degree (a^2/4) (w+1))) 4).trans
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have h₁ : 8 ≤ (w:ℝ)^2 := by nlinarith
  linarith only [degree_price hw ha,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (w:ℝ)^17 by positivity)]

lemma energy_price {D : ℝ} (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) (hd : 1+D ≤ w) :
    (rounds (a^2/4) 0:ℝ)^2 * (1+D) ≤ (w:ℝ)^32 := by
  have h := pow_le_pow_left₀ (by positivity) (round_price hw ha (Nat.zero_le _)) 2
  apply (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
  rw [← pow_mul,← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma price_late : ∀ᶠ w : ℕ in atTop, (w:ℝ)^32 ≤ exp w ∧ 100 ≤ (w:ℝ) := by
  have he := ((tendsto_pow_const_div_const_pow_of_one_lt 32 (show 1 < exp 1 by
    exact one_lt_exp_iff.mpr zero_lt_one))).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [he,eventually_ge_atTop 100] with w hw hw'
  have hu : (w:ℝ)^32 / exp 1 ^ w < 1 := hw
  rw [div_lt_one (by positivity),← exp_nat_mul,mul_one] at hu
  exact ⟨hu.le,by exact_mod_cast hw'⟩


end Gate

end Aux
end
end Fifteen
end

-- GateSupply
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.WedgeGrid CMGold Fifteen.ConeSelection
namespace Gate

variable {m n w r : ℕ} {z : O} {ε δ c C t a D : ℝ}
  {q : FiberShell m z ε δ c C t} {i j k : Fin 5} [Fintype (Γ n)]

structure Ready (q : FiberShell m z ε δ c C t) (n : ℕ) [Fintype (Γ n)]
    (i j k : Fin 5) (a : ℝ) (w : ℕ) : Prop where
  density : 0 < q.density
  mass : 0 ≤ totalMass (q.F n)
  radius : 100 ≤ (w:ℝ)
  edge : Window.OnEdges n m (scaleT t) z (a/4) (auxGate q n i j k a)
  support : ∀ x ∉ q.selCenters (inner t) n, ∀ y ∈ q.lattice, ht y ≤ (inner t:ℝ)/2 →
    trial i j k q n a w (x+gridMap n y) = 0
  energy : ∑ x, ‖auxGate q n i j k a x‖^2 ≤
    (w:ℝ)^32 * totalMass (q.F n) * q.density
  error : ∑ x, ‖auxGate q n i j k a x - trial i j k q n a w x‖^2 ≤
    exp (-(w:ℝ)) * totalMass (q.F n) * q.density
  small : ∑ x, ‖trial i j k q n a w x‖^4 ≤
    exp ((w:ℝ)^20) * totalMass (q.F n) * q.density^3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma ready {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (hB : (r:ℝ)^126 * B ≤ (inner t:ℝ)/2)
    (hw : 100 ≤ (w:ℝ)) (hr : w ≤ r) (hwe : (w:ℝ)^32 ≤ exp w)
    (ha : 1/(w:ℝ) ≤ a) (hu : a ≤ 1) (hij : i ≠ j)
    (hd : 1+D ≤ w) (hp : 0 < q.density) (hm : 0 ≤ totalMass (q.F n))
    (hf : (∑ x, shiftAvg q i j k n x ^ 4) ≤ D * totalMass (q.F n) * q.density^3) :
    Ready q n i j k a w := by
  have hpw : (0:ℝ) < w := by linarith
  have ha' := lt_of_lt_of_le (one_div_pos.mpr hpw) ha
  have h₂ := shifted_second q i j k hp hf
  have ht := energy_price hw ha hd
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hm) hp.le
  refine ⟨hp,hm,hw,edge i j k q ha' hu hij,trial_small q i j k hij hb h ha' w
    ((height_price hb hw ha (Nat.cast_le.mpr hr)).trans hB),?_,?_,?_⟩
  · apply ((energy i j k q ha' hu).trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
    exact le_trans (le_of_eq (by ring)) h₁
  · apply ((distance i j k q ha' hu w).trans
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ht.trans hwe) hm) hp.le
    apply le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hv
      (sq_nonneg (exp (-(w:ℝ))))).trans ?_)
    rw [← mul_assoc,← mul_assoc,← exp_nat_mul,← exp_add]
    push_cast
    rw [show 2 * -(w:ℝ) + w = -(w:ℝ) by ring]
  · obtain ⟨ψ,hψ,he⟩ := trial_band (n:=n) q i j k hij hb h ha' w
    rw [he]
    have h₄ := hψ.fourth (shifted q i j k n)
    rw [shifted_fourth] at h₄
    apply (h₄.trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hm
    have hd' : D ≤ exp w := by linarith only [hd,add_one_le_exp w]
    apply (mul_le_mul_of_nonneg_left hd' (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right (coeff_price hw ha) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,pow_succ (w:ℝ) 19]
    have hw' : 1 ≤ (w:ℝ) := by linarith
    linarith only [le_self_pow₀ hw' (by decide : 19 ≠ 0),
      mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (w:ℝ)^19 by positivity)]


lemma Ready.support' (h : Ready q n i j k a w) (x : Γ n) (hx : x ∉ q.selCenters (inner t) n) :
    trial i j k q n a w x = 0 := by
  simpa using h.support x hx 0 q.lattice.zero_mem (by rw [ht_zero]; positivity)

lemma Ready.prepared (h : Ready q n i j k a w) (hr : w ≤ r) (hr' : (r:ℝ)^20 ≤ exp w) :
    Window.Prepared q n t r ((w:ℝ)^32) (auxGate q n i j k a) := by
  have hw := h.radius
  have hw' : 1 ≤ (w:ℝ) := by linarith
  have hr₀ : (w:ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr₁ : 0 < (r:ℝ) := by linarith
  refine ⟨_,h.support,h.energy,h.error.trans ?_,h.small.trans ?_⟩
  · rw [le_div_iff₀ (by positivity),mul_right_comm,mul_right_comm _ _ ((r:ℝ)^20)]
    gcongr
    · exact h.density.le
    · exact h.mass
    rw [exp_neg,← div_eq_inv_mul]
    exact (div_le_one_of_le₀ hr' (exp_pos _).le).trans (one_le_pow₀ hw')
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg h.density.le _)
    apply mul_le_mul_of_nonneg_right _ h.mass
    apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (one_le_pow₀ hw')))
    exact exp_le_exp.mpr ((pow_le_pow_right₀ hw' (by decide : 20 ≤ 400)).trans
      (pow_le_pow_left₀ (by positivity) hr₀ _))



lemma Ready.few (h : Ready q n i j k a w) (S : Finset (Γ n))
    (hs : (S.card:ℝ) ≤ exp (-((w:ℝ)^25)) * totalMass (q.F n)/q.density) :
    (∑ x ∈ S, ‖trial i j k q n a w x‖^2) ≤
      exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
  have hp := h.density
  have hm := h.mass
  have h₁ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ‖trial i j k q n a w x‖^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    show ∀ x : ℝ, (x^2)^2=x^4 by intro x;ring] at h₁
  have h₂ := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun x => ‖trial i j k q n a w x‖^4)
    (fun _ _ _ => by positivity)).trans h.small
  apply le_of_sq_le_sq _ (by positivity)
  apply h₁.trans
  apply (mul_le_mul hs h₂ (by positivity) (by positivity)).trans
  have he : exp (-((w:ℝ)^25)) * exp ((w:ℝ)^20) ≤ exp (-(w:ℝ))^2 := by
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    have hw := h.radius
    have hw' : 1 ≤ (w:ℝ) := by linarith
    have h₃ : 3 ≤ (w:ℝ)^5 := by linarith only [hw,le_self_pow₀ hw' (by decide : 5 ≠ 0)]
    linarith only [le_self_pow₀ hw' (by decide : 20 ≠ 0),
      mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ (w:ℝ)^20 by positivity)]
  convert mul_le_mul_of_nonneg_right he (sq_nonneg (totalMass (q.F n)*q.density)) using 1
  · field_simp
    <;> ring
  · ring

lemma Ready.sparse (h : Ready q n i j k a w) (S : Finset (Γ n))
    (hs : ((S ∩ q.selCenters (inner t) n).card:ℝ) ≤
      exp (-((w:ℝ)^25)) * totalMass (q.F n)/q.density) :
    (∑ x ∈ S, ‖auxGate q n i j k a x‖^2) ≤
      4 * exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
  let f := auxGate q n i j k a
  let g := trial i j k q n a w
  have he : (∑ x ∈ S, ‖g x‖^2) ≤ exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
    rw [← sum_subset (inter_subset_left (s₂:=q.selCenters (inner t) n))
      (fun x hx hx' => by rw [show g x = 0 from h.support' x
        (fun hh => hx' (mem_inter.mpr ⟨hx,hh⟩)),norm_zero]; norm_num)]
    exact h.few _ hs
  have hd := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f:=fun x => ‖f x-g x‖^2) (fun _ _ _ => sq_nonneg _)).trans h.error
  have hh (x) : ‖f x‖^2 ≤ 2 * ‖f x-g x‖^2 + 2 * ‖g x‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f x) (g x)) 2).trans
    nlinarith [sq_nonneg (‖f x-g x‖ - ‖g x‖)]
  apply (sum_le_sum fun x _ => hh x).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [he,hd]


end Gate

end Aux
end
end Fifteen
end
