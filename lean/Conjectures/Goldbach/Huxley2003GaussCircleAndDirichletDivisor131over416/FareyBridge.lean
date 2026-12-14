import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyAperture

/-!
Exact correspondence to the unaltered frequency sum.
For each r=0,1,2,3 the arch support is precisely the polygon mask at
k=4p+r, including both stationary endpoints. Sum the four signed
reindexed pieces and then combine low, narrow and wide branches into
the Prefix needed by signed_saw.
-/

/- RiderPayout -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
open scoped Classical
variable {s : Sector} {N a b H J n k r p : ℕ}

theorem credit (s : Sector) (N n p r : ℕ) (hp : 1≤ p) (hr : r< 4) :
    ((a:ℝ) ≤ turn (amper s N n) (grid 4 r) p ∧
      turn (amper s N n) (grid 4 r) p ≤ b) ↔ arcMask s N a b r n (4*p+r) := by
  have hd := zero_lt_one.trans_le (den_bounds s).1
  have hA : 0≤ amper s N n := by unfold amper;positivity
  have hq : 0<(p:ℝ)+grid 4 r := by unfold grid;positivity
  have h4 : ((4*p+r:ℕ):ℝ)=4*((p:ℝ)+grid 4 r) := by unfold grid;push_cast;ring
  rw [arcMask.inequalities,turn,Real.le_sqrt (by positivity) (by positivity),
    Real.sqrt_le_iff,le_div_iff₀ hq,div_le_iff₀ hq,h4]
  constructor
  · rintro ⟨h1,_,h2⟩
    exact ⟨by linarith,by linarith,by omega⟩
  · rintro ⟨h1,h2,_⟩
    exact ⟨by linarith,by positivity,by linarith⟩

def payout (s : Sector) (N a b n r : ℕ) :=
  arch a b (amper s N n) (grid 4 r) (rate s N n a)

theorem Slice.payout_mem (g : Slice N a b H J)
    (hR : 16≤ rate s N n a) (hr : r< 4) :
    p ∈ payout s N a b n r ↔ arcMask s N a b r n (4*p+r) := by
  rw [payout,arch_mem]
  constructor
  · rintro ⟨⟨⟨hp,_⟩,_⟩,h⟩
    exact (credit s N n p r hp hr).mp h
  · intro hm
    obtain ⟨h1,h2⟩ := g.rates hm
    have h3 : 16≤ 4*p+r := by exact_mod_cast hR.trans h1
    have hp : 1≤ p := by omega
    have h4 : ((4*p+r:ℕ):ℝ)=4*((p:ℝ)+grid 4 r) := by unfold grid;push_cast;ring
    have hw : 0≤ grid 4 r := by unfold grid;positivity
    exact ⟨⟨⟨hp,Nat.le_floor (by linarith)⟩,by linarith,by linarith⟩,
      (credit s N n p r hp hr).mpr hm⟩

def token (s : Sector) (r : ℕ) := rootTwist s 0 r

theorem split_twist (s : Sector) (n r : ℕ) :
    rootTwist s n r = e ((n:ℝ)*shift s)*token s r := by
  simp [token,rootTwist,show e 0=1 by simp [e]]

theorem loaded_tone (s : Sector) (N : ℕ) (hn : 1≤ n) (hk : 1≤ k) :
    e ((n:ℝ)*shift s)*(n*radBase s N (n*k)) =
      fresnel (stretch N)*quart n*(radScale s N k:ℂ)*tone (speed s N) (shift s) (rayOf (n,k)) := by
  have hd := zero_lt_one.trans_le (den_bounds s).1
  have hq : Real.sqrt ((N:ℝ)*((n*k:ℕ):ℝ)/den s)=
      speed s N * Real.sqrt (rootProduct (rayOf (n,k))) := by
    rw [speed,←Real.sqrt_mul (by positivity)]
    simp only [rootProduct,rayOf,Int.cast_natCast]
    push_cast;ring_nf
  have hw : (n:ℂ)*(radScale s N (n*k):ℂ)=(quart n:ℂ)*(radScale s N k:ℂ) := by
    exact_mod_cast radial_sep s N hn hk
  unfold radBase tone
  rw [hq,e_add]
  simp only [rayOf,Int.cast_natCast,mul_comm (shift s)]
  linear_combination e ((n:ℝ)*shift s)*e (speed s N*Real.sqrt (rootProduct ((n:ℤ),(k:ℤ)))) * fresnel (stretch N) * hw

theorem Slice.sum_id (g : Slice N a b H J) (hn : n ∈ Icc H J)
    (hR : 16≤ rate s N n a) (hr : r< 4) :
    rootTwist s n r*rootAction s N a b n (grid 4 r)=
      token s r*fresnel (stretch N)*loaded s N a b r H n := by
  let K := Icc (basement N a H) (rooftop N H)
  let F := fun k => token s r*fresnel (stretch N)*
    ((quart n:ℂ)*((radScale s N k:ℂ)*ink s N a b r n k))
  have he : token s r*fresnel (stretch N)*loaded s N a b r H n =
      ∑ k ∈ K with arcMask s N a b r n k,F k := by
    rw [sum_filter_of_ne]
    · unfold loaded F K
      simp_rw [mul_sum]
    · intro k hk hne
      by_contra h
      simp [F,ink,h] at hne
  rw [he,rootAction,ite_eq_left hR,dualAction]
  have ht : (∑ p ∈ harmonics (rate s N n a) (grid 4 r),
      rootTerm a b (amper s N n) (grid 4 r) (stretch N) p) =
      ∑ p ∈ payout s N a b n r, stationaryWave (amper s N n) (p+grid 4 r)
        (stretch N) (localWidth (amper s N n) (grid 4 r) p) := by
    rw [payout,arch,sum_filter];rfl
  rw [ht,mul_sum]
  refine sum_bij' (fun p _ => 4*p+r) (fun k _ => k/4) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hm := (g.payout_mem hR hr).mp hp
    exact mem_filter.mpr ⟨g.crate_range hn hm,hm⟩
  · intro k hk
    have hm := (mem_filter.mp hk).2
    have hr' := hm.2.2
    exact (g.payout_mem hR hr).mpr (by rwa [show 4*(k/4)+r=k by omega])
  · intro p hp;omega
  · intro k hk
    have h2 := (mem_filter.mp hk).2.2.2
    omega
  · intro p hp
    have hm := (g.payout_mem hR hr).mp hp
    have h1 := g.first.trans (mem_Icc.mp hn).1
    have h2 : 1≤ p := (arch_mem.mp hp).1.1.1
    have h3 : 1≤ 4*p+r := by omega
    rw [radial_wave s h1 h2,split_twist]
    simp only [F,ink,ite_eq_left hm]
    rw [mul_comm (e _),mul_assoc,loaded_tone s N h1 h3]
    ring

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RiderPrefix3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {s : Sector} {N a b H J : ℕ}

theorem Slice.root_bound (g : Slice N a b H J) (h : Wide N a H) (s : Sector) :
    ‖∑ n ∈ Icc H J,rootFreq s N a b n‖ ≤ 512*fareTax N*H*markV N := by
  have hf := fareTax_one g.number
  have hm := (ruler_props g.number).2.1.trans (ruler_props g.number).2.2.1
  have hh (n : ℕ) (hn : n ∈ Icc H J) :
      rootFreq s N a b n=∑ r ∈ range 4,token s r*fresnel (stretch N)*loaded s N a b r H n := by
    rw [rootFreq_eq]
    exact sum_congr rfl fun r hr => g.sum_id hn (g.active h s hn).2 (mem_range.mp hr)
  rw [sum_congr rfl hh,sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ range 4, 4*(32*fareTax N*H*markV N) := by
      refine sum_le_sum fun r hr => ?_
      rw [←mul_sum,norm_mul,norm_mul]
      have ht : ‖token s r‖ ≤ 1 := rootTwist_le s 0 r
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) ht).trans
        (fresnel_norm (Real.sqrt_nonneg _))) (g.weighted h s (mem_range.mp hr))
          (norm_nonneg _) (by norm_num)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat];ring

def allowance (N : ℕ) := 200000000000*fareTax N*markV N

theorem allowance_positive (hN : 2≤ N) : 0< allowance N := by
  have hf := fareTax_one hN
  have hm := (ruler_props hN).2.1.trans (ruler_props hN).2.2.1
  unfold allowance;positivity

theorem Slice.count (g : Slice N a b H J) {f : ℕ → ℂ} {B : ℝ} (hb : 0≤ B)
    (h : ∀ n ∈ Icc H J,‖f n‖ ≤ B) :
    ‖∑ n ∈ Icc H J,f n‖ ≤ (2*H:ℝ)*B := by
  have h1 := g.last
  have h2 := g.first
  have h3 : ((Icc H J).card:ℝ) ≤ 2*H := by
    exact_mod_cast (show (Icc H J).card≤ 2*H by rw [Nat.card_Icc];omega)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h3 hb))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum h

set_option maxRecDepth 3500 in
theorem Slice.block (g : Slice N a b H J) (ht : 4096≤ ruler N) (s : Sector) :
    ‖∑ n ∈ Icc H J,freq (segment s a b) (arg s N) n‖ ≤ H*allowance N := by
  obtain ⟨_,hu,hv,_⟩ := ruler_props g.number
  have hV := hu.trans hv
  have hf := fareTax_one g.number
  have hh : (0:ℝ)≤ H := by positivity
  have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh hf)
    (show 0≤ markV N by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv hh
  by_cases h : Wide N a H
  · have hB : ‖∑ n ∈ Icc H J, (freq (segment s a b) (arg s N) n-rootFreq s N a b n)‖ ≤
        (2*H:ℝ)*(80000*U N) := by
      refine g.count (by positivity) ?_
      exact fun n hn => freq_root_error s g.number (by linarith [g.left])
        g.order g.double g.cap (g.active h s hn).1
    rw [sum_sub_distrib] at hB
    exact (norm_le_norm_sub_add _ (∑ n ∈ Icc H J,rootFreq s N a b n)).trans
      ((add_le_add hB (g.root_bound h s)).trans
        (by unfold allowance;linarith only [h1,h2,mul_nonneg hh (show 0≤ markV N by positivity)]))
  refine le_trans (g.count (B:=65000000000*markV N) (by positivity) ?_) ?_
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hn
    refine needle_freq s g.number g.left g.order g.double g.cap (g.first.trans hl)
      ((Nat.cast_le.mpr hr).trans g.cutoff) ?_
    by_cases ha : (a:ℝ)≤(ruler N)^163
    · exact Or.inl ha
    right
    by_contra! hc
    have hn' : (n:ℝ) ≤ 2*H := by exact_mod_cast hr.trans g.last
    exact h ⟨ht,(lt_of_not_ge ha).le,hc.le.trans (mul_le_mul_of_nonneg_right hn' (by positivity))⟩
  · unfold allowance
    linarith only [h1,mul_nonneg hh (show 0≤ markV N by positivity)]

theorem linear_accumulate (f : ℕ → ℂ) {B : ℝ} (hb : 0≤ B) (J : ℕ)
    (h : ∀ j≤ J,1≤ j → ‖∑ n ∈ Icc (j/2+1) j,f n‖ ≤ ((j/2:ℕ)+1:ℝ)*B) :
    ‖∑ n ∈ Icc 1 J,f n‖ ≤ (J:ℝ)*(2*B) := by
  induction J using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j=0
    · simp [hj]
    have ht : j/2< j := Nat.div_lt_self (by omega) (by decide)
    have hi := ih _ ht (fun k hk => h k (hk.trans ht.le))
    have he : ∑ n ∈ Icc 1 (j/2),f n + ∑ n ∈ Icc (j/2+1) j,f n = ∑ n ∈ Icc 1 j,f n := by
      have eq (a b : ℕ) : Icc a b=Ico a (b+1) := by ext;simp
      rw [eq,eq,eq]
      exact sum_Ico_consecutive f (by omega) (by omega)
    have h1 : 2*((j/2:ℕ):ℝ)+((j/2:ℕ)+1:ℝ)≤ 2*j := by
      exact_mod_cast (show 2*(j/2)+(j/2+1)≤ 2*j by omega)
    rw [←he]
    exact (norm_add_le _ _).trans ((add_le_add hi (h j le_rfl (by omega))).trans
      (by linarith [mul_le_mul_of_nonneg_right h1 hb]))

set_option maxRecDepth 3500 in
theorem full_prefix (s : Sector) {K : ℕ} (hN : 2≤ N) (ht : 4096≤ ruler N) (ha : 2≤ a)
    (hab : a≤ b) (hb : b≤ 2*a) (hcap : b≤ N.sqrt) (hk : (K:ℝ)≤ a/markV N) :
    Prefix (segment s a b) (arg s N) K (2*allowance N) := by
  intro L _ hL
  refine linear_accumulate _ (allowance_positive hN).le _ ?_
  intro j hj h1
  have h : Slice N a b (j/2+1) j := ⟨hN,ha,hab,hb,hcap,by omega,by omega,by omega,
    (Nat.cast_le.mpr (hj.trans hL)).trans hk⟩
  simpa only [Nat.cast_add,Nat.cast_one] using h.block ht s

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
