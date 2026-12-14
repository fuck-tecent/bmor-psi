import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeylDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticShiftDivisors

section
namespace KawadaWooley.QuinticMonomial
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuinticWeight
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
/-- Quintic Weyl bound on rational arcs of an arbitrary fixed positive width. -/
theorem quintic_dichotomy_scaled {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {A L : ℕ},
      1 ≤ P → 0 ≤ θ → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^5)‖
      S ≤ C*P^(15/16+ε) ∨ ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧
        (q:ℝ)*(1+|θ-(a:ℝ)/q| *P^5) < ρ*P^(5/16:ℝ) ∧
        S ≤ C*w5 q*P/(1+|θ-(a:ℝ)/q| *P^5) := by
  obtain ⟨C,hC,hw⟩ := quintic_dichotomy hε
  obtain ⟨K,hK⟩ : ∃ K : ℝ, K = 5^3125*ρ^(-(1/5):ℝ) := ⟨_,rfl⟩
  let B := max C (C*K)
  have hB : C ≤ B := le_max_left ..
  refine ⟨B,hC.trans_le hB,?_⟩
  intro P θ A L hP hθ hA hL
  have hp : 0 < P := zero_lt_one.trans_le hP
  rcases hw hP hθ hA hL with h|⟨a,q,hq,hcop,_,h⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
  let t := |θ-(a:ℝ)/q| *P^5
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 < 1+t := by linarith
  have hwn := w5_nonneg q
  by_cases hf : ρ*P^(5/16:ℝ) ≤ (q:ℝ)*(1+t)
  · left
    have hd' := QuinticPruning.height_decay (η:=0) (ν:=1/5) (mul_pos hr (Real.rpow_pos_of_pos hp _)) ht hq
      (by norm_num) (by norm_num) (by norm_num) hf
    rw [Real.rpow_zero,one_mul,Real.mul_rpow hr.le (Real.rpow_nonneg hp.le _),
      ←Real.rpow_mul hp.le,show (5/16:ℝ)*(-(1/5))= -(1/16) by norm_num] at hd'
    have hd : w5 q*P/(1+t) ≤ K*P^(15/16:ℝ) := by
      calc _ = (w5 q/(1+t))*P := by ring
           _ ≤ (5^3125*(ρ^(-(1/5):ℝ)*P^(-(1/16):ℝ)))*P := mul_le_mul_of_nonneg_right hd' hp.le
           _ = K*P^(15/16:ℝ) := by
             rw [show (15/16:ℝ)=(-(1/16))+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
             rw [hK]; ring
    have he : P^(15/16:ℝ) ≤ P^(15/16+ε) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    apply h.trans
    calc C*w5 q*P/(1+t) = C*(w5 q*P/(1+t)) := by ring
         _ ≤ C*(K*P^(15/16:ℝ)) := mul_le_mul_of_nonneg_left hd hC.le
         _ = (C*K)*P^(15/16:ℝ) := by ring
         _ ≤ B*P^(15/16+ε) := mul_le_mul (le_max_right ..) he (by positivity) (hC.trans_le hB).le
  · refine Or.inr ⟨a,q,hq,hcop,lt_of_not_ge hf,h.trans ?_⟩
    change C*w5 q*P/(1+t) ≤ B*w5 q*P/(1+t)
    gcongr

end
end KawadaWooley.QuinticMonomial
end

section
namespace KawadaWooley.QuinticMonomial
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuinticWeight
noncomputable section

private theorem norm_neg_phase (θ : ℝ) (A L : ℕ) :
    ‖∑ n ∈ Ioc A (A+L), e ((-θ)*(n:ℝ)^5)‖ = ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^5)‖ := by
  simp_rw [neg_mul,←star_e,←star_sum,norm_star]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
/-- A signed frequency version for the differences produced by bilinear Cauchy-Schwarz. -/
theorem quintic_signed {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {A L : ℕ},
      1 ≤ P → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^5)‖
      S ≤ C*P^(15/16+ε) ∨ ∃ (b : ℤ) (q : ℕ), 0 < q ∧ b.natAbs.Coprime q ∧
        (q:ℝ)*(1+|θ-(b:ℝ)/q| *P^5) < ρ*P^(5/16:ℝ) ∧
        S ≤ C*w5 q*P/(1+|θ-(b:ℝ)/q| *P^5) := by
  obtain ⟨C,hC,hw⟩ := quintic_dichotomy_scaled hr hε
  refine ⟨C,hC,?_⟩
  intro P θ A L hP hA hL
  by_cases hθ : 0 ≤ θ
  · rcases hw hP hθ hA hL with h|⟨a,q,hq,hc,hw',hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨(a:ℤ),q,hq,by simpa using hc,by simpa using hw',by simpa using hs⟩
  rcases hw hP (neg_nonneg.mpr (le_of_not_ge hθ)) hA hL with h|⟨a,q,hq,hc,hw',hs⟩
  · exact Or.inl (by simpa only [norm_neg_phase] using h)
  have hx : |θ-((-(a:ℤ):ℤ):ℝ)/q| = |(-θ)-(a:ℝ)/q| := by
    push_cast
    rw [←abs_neg ((-θ)-(a:ℝ)/q)]
    congr 1
    ring
  refine Or.inr ⟨-(a:ℤ),q,hq,by simpa using hc,?_,?_⟩
  · rw [hx]; exact hw'
  · rw [hx]; simpa only [norm_neg_phase] using hs

end
end KawadaWooley.QuinticMonomial
end

section
namespace KawadaWooley.QuinticBilinear
open KawadaWooley.Bilinear
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuinticMonomial KawadaWooley.QuinticWeight
noncomputable section

def pairFreq (α : ℝ) (p : ℕ × ℕ) := frequency 5 α p.1 p.2

def rectWeyl (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (p : ℕ × ℕ) :=
  ‖correlation 5 α M M' lo hi p.1 p.2‖

def rationalMass (M : ℕ) (θ : ℝ) (r : ℤ × ℕ) : ℝ :=
  w5 r.2/(1+|θ-(r.1:ℝ)/r.2| *(M:ℝ)^5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
/-- Only pairs with a small reduced denominator can exceed the Weyl threshold in the common interval. -/
theorem correlation_arcs {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) {M M' : ℕ} (lo hi : ℕ → ℕ), 0 < M → M' ≤ 2*M →
      ∃ r : ℕ × ℕ → ℤ × ℕ, ∀ p,
        C*(M:ℝ)^(15/16+ε) < rectWeyl α M M' lo hi p →
        0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
          ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^5) < ρ*(M:ℝ)^(5/16:ℝ) ∧
          rectWeyl α M M' lo hi p ≤ C*(M:ℝ)*rationalMass M (pairFreq α p) (r p) := by
  classical
  obtain ⟨C,hC,hw⟩ := quintic_signed hr hε
  refine ⟨C,hC,?_⟩
  intro α M M' lo hi hM hM'
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have heach (p : ℕ × ℕ) :
      ∃ r : ℤ × ℕ, C*(M:ℝ)^(15/16+ε) < rectWeyl α M M' lo hi p →
        0 < r.2 ∧ r.1.natAbs.Coprime r.2 ∧
          (r.2:ℝ)*(1+|pairFreq α p-(r.1:ℝ)/r.2| *(M:ℝ)^5) < ρ*(M:ℝ)^(5/16:ℝ) ∧
          rectWeyl α M M' lo hi p ≤ C*(M:ℝ)*rationalMass M (pairFreq α p) r := by
    by_cases hbig : C*(M:ℝ)^(15/16+ε) < rectWeyl α M M' lo hi p
    · let a := leftEnd M lo p.1 p.2
      let w := width M M' lo hi p.1 p.2
      have hwpos : 0 < w := by
        by_contra! hz
        have he : width M M' lo hi p.1 p.2 = 0 := Nat.eq_zero_of_le_zero hz
        simp [rectWeyl,correlation,he] at hbig
        exact (not_lt_of_ge (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hbig)
      have ha : M ≤ a := le_max_left ..
      have hab : a+w ≤ 2*M := by
        dsimp only [w,width] at hwpos
        dsimp only [a,w,width]
        omega
      have h := hw (θ := pairFreq α p) hMr
        (show (M:ℝ) ≤ (a:ℝ)+1 by exact_mod_cast (show M ≤ a+1 by omega))
        (show ((a+w:ℕ):ℝ) ≤ 2*(M:ℝ) by exact_mod_cast hab)
      rcases h with h|⟨b,q,hq,hc,hn,hh⟩
      · exact (not_lt_of_ge h hbig).elim
      · refine ⟨(b,q),fun _ => ⟨hq,hc,hn,hh.trans_eq ?_⟩⟩
        dsimp only [rationalMass]
        ring
    · exact ⟨(0,1),fun h => (hbig h).elim⟩
  choose r hs using heach
  exact ⟨r,hs⟩

end
end KawadaWooley.QuinticBilinear
end

section
namespace KawadaWooley.QuinticBilinear
open KawadaWooley.Bilinear
open Finset KawadaWooley.QuinticWeight
noncomputable section

/-- Large correlation pairs in the actual, cut-off bilinear sum. -/
def largePairs (T : Finset ℕ) (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (B : ℝ) :=
  (T ×ˢ T).filter (fun p => B < rectWeyl α M M' lo hi p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem quintic_bilinear_arc_budget {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) {M M' : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ)
      (a b : ℕ → ℂ), 0 < M → M' ≤ 2*M →
      let B := C*(M:ℝ)^(15/16+ε)
      let E := largePairs T α M M' lo hi B
      ∃ r : ℕ × ℕ → ℤ × ℕ,
        (∀ p ∈ E, 0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
          ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^5) < ρ*(M:ℝ)^(5/16:ℝ)) ∧
        ‖bilinear 5 α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
          (B*(∑ n ∈ T, ‖b n‖)^2+C*(M:ℝ)*∑ p ∈ E, ‖b p.1‖*‖b p.2‖*rationalMass M (pairFreq α p) (r p)) := by
  classical
  obtain ⟨C,hC,hw⟩ := correlation_arcs hr hε
  refine ⟨C,hC,?_⟩
  intro α M M' T lo hi a b hM hM'
  let B := C*(M:ℝ)^(15/16+ε)
  let V := rectWeyl α M M' lo hi
  let E := largePairs T α M M' lo hi B
  let W := fun p : ℕ × ℕ => ‖b p.1‖*‖b p.2‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW p : 0 ≤ W p := by dsimp [W]; positivity
  obtain ⟨r,hrat⟩ := hw α lo hi hM hM'
  let F := fun p => rationalMass M (pairFreq α p) (r p)
  have hb p (hp : p ∈ E) : B < V p := (mem_filter.mp hp).2
  refine ⟨r,fun p hp => ⟨(hrat p (hb p hp)).1,(hrat p (hb p hp)).2.1,(hrat p (hb p hp)).2.2.1⟩,?_⟩
  apply (bilinear_square_le 5 α M M' T lo hi a b).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  change (∑ n ∈ T, ∑ k ∈ T, W (n,k)*V (n,k)) ≤ B*(∑ n ∈ T, ‖b n‖)^2+C*M*(∑ p ∈ E, W p*F p)
  have he : ∑ p ∈ T ×ˢ T, W p = (∑ n ∈ T, ‖b n‖)^2 := by
    rw [sum_product,pow_two,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [W]
    rw [mul_sum]
  rw [←sum_product',←he,Finset.mul_sum,Finset.mul_sum]
  change (∑ p ∈ T ×ˢ T, W p*V p) ≤ _+(∑ p ∈ (T ×ˢ T).filter (fun p => B < V p), C*M*(W p*F p))
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases h : B < V p
  · rw [ite_eq_left h]
    have hsum : V p ≤ C*M*F p := (hrat p h).2.2.2
    apply (mul_le_mul_of_nonneg_left hsum (hW p)).trans
    nlinarith only [mul_nonneg hB (hW p)]
  · rw [ite_eq_right h,add_zero,mul_comm B]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hW p)

end
end KawadaWooley.QuinticBilinear
end

section
namespace KawadaWooley.QuinticShift
noncomputable section

/-- Primitive coordinates for two ordered columns of a bilinear quintic sum. -/
def coords (x y : ℕ) : ℕ × ℕ × ℕ :=
  let g := x.gcd y
  (g,x/g,y/g-x/g)

theorem coords_spec {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    let (g,n,l) := coords x y
    0 < g ∧ 0 < n ∧ 0 < l ∧ n.Coprime l ∧
      g*n=x ∧ g*(n+l)=y ∧ x^5+(g^5*l)*dividedDiff n l=y^5 := by
  let g := x.gcd y
  let n := x/g
  let m := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hx' : g*n=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy' : g*m=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hg
  have hnm : n < m := by
    by_contra! hc
    have hh := Nat.mul_le_mul_left g hc
    omega
  have hh : n+(m-n)=m := Nat.add_sub_of_le hnm.le
  have hc : n.Coprime m := Nat.coprime_div_gcd_div_gcd hg
  change 0 < g ∧ 0 < n ∧ 0 < m-n ∧ n.Coprime (m-n) ∧ g*n=x ∧ g*(n+(m-n))=y ∧ _
  refine ⟨hg,hn,Nat.sub_pos_of_lt hnm,(Nat.coprime_sub_self_right hnm.le).mpr hc,hx',by rwa [hh],?_⟩
  change x^5+(g^5*(m-n))*dividedDiff n (m-n)=y^5
  calc _ = g^5*(n^5+(m-n)*dividedDiff n (m-n)) := by rw [←hx',mul_pow]; ring
       _ = g^5*(n+(m-n))^5 := by rw [shifted_fifth]
       _ = y^5 := by rw [hh,←mul_pow,hy']

theorem coords_injective {x y x' y' : ℕ} (hx : 0 < x) (hy : x < y)
    (hx' : 0 < x') (hy' : x' < y') (h : coords x y=coords x' y') :
    x=x' ∧ y=y' := by
  have h₁ := coords_spec hx hy
  have h₂ := coords_spec hx' hy'
  generalize he : coords x y = t at h₁ h
  rw [←h] at h₂
  rcases t with ⟨g,n,l⟩
  exact ⟨h₁.2.2.2.2.1.symm.trans h₂.2.2.2.2.1,h₁.2.2.2.2.2.1.symm.trans h₂.2.2.2.2.2.1⟩

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticBilinear
open KawadaWooley.Bilinear
open Finset KawadaWooley.QuinticWeight
noncomputable section

theorem unsigned_pair_error (θ : ℝ) (b : ℤ) (q : ℕ) :
    abs (abs θ-(b.natAbs:ℝ)/q) ≤ abs (θ-(b:ℝ)/q) := by
  have hb : abs ((b:ℝ)/q) = (b.natAbs:ℝ)/q := by
    simp only [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  rw [←hb]
  exact abs_abs_sub_abs_le_abs_sub ..

theorem unsigned_pair_mass (M : ℕ) (θ : ℝ) (b : ℤ) (q : ℕ) :
    rationalMass M θ (b,q) ≤ w5 q/(1+abs (abs θ-(b.natAbs:ℝ)/q)*(M:ℝ)^5) := by
  apply div_le_div_of_nonneg_left (w5_nonneg _) (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (unsigned_pair_error θ b q)
    (pow_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ)) 5)) 1

/-- The absolute pair-frequency in primitive coordinates has positive dilation g⁵ l D(n,l). -/
theorem primitive_frequency {x y : ℕ} (hx : 0 < x) (hxy : x<y) {α : ℝ} (hα : 0 ≤ α) :
    let (g,n,l) := KawadaWooley.QuinticShift.coords x y
    abs (pairFreq α (x,y)) = (g:ℝ)^5*l*(KawadaWooley.QuinticShift.dividedDiff n l:ℝ)*α := by
  have h := KawadaWooley.QuinticShift.coords_spec hx hxy
  generalize he : KawadaWooley.QuinticShift.coords x y = t at h ⊢
  rcases t with ⟨g,n,l⟩
  obtain ⟨_,_,_,_,_,_,hp⟩ := h
  have hh : (x:ℝ)^5+((g:ℝ)^5*l)*(KawadaWooley.QuinticShift.dividedDiff n l:ℝ)=(y:ℝ)^5 := by exact_mod_cast hp
  dsimp only [pairFreq,frequency]
  have hp' : (x:ℝ)^5 ≤ (y:ℝ)^5 := pow_le_pow_left₀ (Nat.cast_nonneg x) (by exact_mod_cast hxy.le) 5
  rw [abs_mul,abs_of_nonneg hα,abs_of_nonpos (sub_nonpos.mpr hp')]
  linear_combination -α*hh

end
end KawadaWooley.QuinticBilinear
end
