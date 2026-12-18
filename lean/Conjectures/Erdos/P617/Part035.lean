import Mathlib
import Conjectures.Erdos.P617.Part034
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Elm
open Gem Cedar Local617 Sprig Wall Quartz
variable {N : SimpleGraph V} {Z H L M A m n d l B T R J E I u : ℕ} {pay : Gate}
def Close (r Z H : ℕ) (pay : Gate) : Prop :=
  ∀ {V : Type} [Fintype V] {N : SimpleGraph V} {X C Y F : Finset V} {a : ℕ} {δ : ℝ},
    Pivot N X r Z H a δ pay → Best N X C Y F r Z H →
    Stop (fromGraph N) Y (excess N X r Z) δ Z pay → False

lemma old (ok : Orchid.solve r Z H L A m n pay) : Close r Z H pay :=
  fun P o s => Orchid.closed P o.toOrbit s ok

lemma basic (w : 2*M+Z*(Z+1) ≤ 2*(r-1)*Z+1) (ok : Flat r Z H H M 0 pay) :
    Close r Z H pay := by
  intro V _ N X C Y F a δ P o s
  exact flat P o.toOrbit s o.small (quota o.toOrbit w)
    (by rw [Nat.cast_zero];exact sum_nonneg fun j hj => excess_nn P.mi j (o.sub (o.sc hj))) ok

lemma twins (w : 2*M+Z*(Z+1) ≤ 2*(r-1)*Z+1)
    (q : 2*(Z+2)*m+(Z+1)*((Z+1)*(Z+2)) < (Z+1)*(2*(r-1)*(Z+1))+2*(Z+2))
    (lo : Flat r Z H H M H pay) (hi : Flat r Z H H m 0 pay) :
    Close r Z H pay := by
  intro V _ N X C Y F a δ P o s
  rcases o.rich (le_refl H) q with h|h
  · exact flat P o.toOrbit s o.small (quota o.toOrbit w) h lo
  exact flat P o.toOrbit s o.small h
    (by rw [Nat.cast_zero];exact sum_nonneg fun j hj => excess_nn P.mi j (o.sub (o.sc hj))) hi

lemma special (w : 2*M+Z*(Z+1) ≤ 2*(r-1)*Z+1)
    (q : 2*((L-1)+Z*(r-1)+(L-1))+(Z+1)*(Z+2) < 2*(r-1)*(Z+1))
    (lo : ∀ d,H ≤ d → d < L → Single r Z H d H pay) (hi : Flat r Z H L M 0 pay) :
    Close r Z H pay := by
  intro V _ N X C Y F a δ P o s
  by_cases l : ∀ i ∈ F,L ≤ Gem.holes N C i
  · exact flat P o.toOrbit s l (quota o.toOrbit w)
      (by rw [Nat.cast_zero];exact sum_nonneg fun j hj => excess_nn P.mi j (o.sub (o.sc hj))) hi
  push Not at l
  obtain ⟨i,hi,sm⟩ := l
  have atLeast := o.small i hi
  refine single P o.toOrbit s hi rfl ?_ (lo _ atLeast sm)
  rcases o.gain i hi with t|t
  · exact (Nat.cast_le.mpr atLeast).trans t
  have z : (F.erase i).card=Z := by have := card_erase_add_one hi;rw [o.count] at this;omega
  have u : (∑ j ∈ F.erase i,Gem.holes N C j) ≤ Z*(r-1) := by
    rw [← z,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro j hj
    have b := o.size
    have l := o.large _ (mem_erase.mp hj).2
    omega
  unfold miss at t
  rw [← add_sum_erase _ _ hi] at t
  omega

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Pine.Trial r Z H I pay ∧ choice r Z I ∧ Close r Z H pay

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h⟩ := clump P za pa v g hx ny
  obtain ⟨Y,F,q,s⟩ := best P h
  exact c P q s


lemma plan35 (p : 1 ≤ Z) (q : Z*(Z+3) < 35) : Plan 35 Z (Hazel.gate 35 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,36,Or.inl (by decide +kernel),Seed.test35z1,by decide +kernel,?_⟩
    exact special (M:=33) (L:=5) (by decide) (by decide) (by
      intro d l u
      interval_cases d
      · exact ⟨75925,26000,97925,2307513,by decide +kernel⟩
      · exact ⟨80000,26000,76000,2051998,by decide +kernel⟩)
      ⟨77124,40000,2852,503,1742507,by decide +kernel⟩
  · refine ⟨4,36,Or.inr (by decide +kernel),Seed.test35z2,by decide +kernel,?_⟩
    exact old (L:=6) (A:=75700) (m:=2665) (n:=470) (by decide +kernel)
  · refine ⟨7,36,Or.inr (by decide +kernel),Seed.test35z3,by decide +kernel,?_⟩
    exact twins (M:=96) (m:=101) (by decide) (by decide)
      ⟨73838,57143,2135,534,3267003,by decide +kernel⟩
      ⟨75172,57143,2846,393,2661268,by decide +kernel⟩
  · refine ⟨13,36,Or.inr (by decide +kernel),Seed.test35z4,by decide +kernel,?_⟩
    exact twins (M:=126) (m:=130) (by decide) (by decide)
      ⟨71970,38462,2187,306,5020495,by decide +kernel⟩
      ⟨75698,38462,2400,280,3343984,by decide +kernel⟩

lemma plan36 (p : 1 ≤ Z) (q : Z*(Z+3) < 36) : Plan 36 Z (Hazel.gate 36 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,37,Or.inl (by decide +kernel),Seed.test36z1,by decide +kernel,?_⟩
    exact special (M:=34) (L:=5) (by decide) (by decide) (by
      intro d l u
      interval_cases d
      · exact ⟨75925,26000,97925,2355663,by decide +kernel⟩
      · exact ⟨80000,26000,76000,2091998,by decide +kernel⟩)
      ⟨76640,40000,2773,484,1817969,by decide +kernel⟩
  · refine ⟨4,37,Or.inr (by decide +kernel),Seed.test36z2,by decide +kernel,?_⟩
    exact old (L:=6) (A:=75200) (m:=2612) (n:=449) (by decide +kernel)
  · refine ⟨8,37,Or.inr (by decide +kernel),Seed.test36z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2317) (n:=411) (by decide +kernel)
  · refine ⟨12,37,Or.inr (by decide +kernel),Seed.test36z4,by decide +kernel,?_⟩
    exact twins (M:=130) (m:=134) (by decide) (by decide)
      ⟨72020,41667,2142,313,4874789,by decide +kernel⟩
      ⟨75061,41667,2380,280,3416462,by decide +kernel⟩

lemma plan37 (p : 1 ≤ Z) (q : Z*(Z+3) < 37) : Plan 37 Z (Hazel.gate 37 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,38,Or.inl (by decide +kernel),Seed.test37z1,by decide +kernel,?_⟩
    exact special (M:=35) (L:=5) (by decide) (by decide) (by
      intro d l u
      interval_cases d
      · exact ⟨75925,26000,97925,2403813,by decide +kernel⟩
      · exact ⟨80000,26000,76000,2131998,by decide +kernel⟩)
      ⟨76188,40000,2698,467,1893354,by decide +kernel⟩
  · refine ⟨4,38,Or.inr (by decide +kernel),Seed.test37z2,by decide +kernel,?_⟩
    exact old (L:=6) (A:=75000) (m:=2546) (n:=438) (by decide +kernel)
  · refine ⟨8,38,Or.inr (by decide +kernel),Seed.test37z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2323) (n:=380) (by decide +kernel)
  · refine ⟨10,38,Or.inr (by decide +kernel),Seed.test37z4,by decide +kernel,?_⟩
    exact twins (M:=134) (m:=138) (by decide) (by decide)
      ⟨72470,50000,1950,389,4513817,by decide +kernel⟩
      ⟨74479,50000,2327,312,3489337,by decide +kernel⟩

lemma plan38 (p : 1 ≤ Z) (q : Z*(Z+3) < 38) : Plan 38 Z (Hazel.gate 38 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,39,Or.inl (by decide +kernel),Seed.test38z1,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75800) (m:=2627) (n:=451) (by decide +kernel)
  · refine ⟨4,39,Or.inr (by decide +kernel),Seed.test38z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2363) (n:=532) (by decide +kernel)
  · refine ⟨7,39,Or.inr (by decide +kernel),Seed.test38z3,by decide +kernel,?_⟩
    exact old (L:=7) (A:=75000) (m:=2075) (n:=462) (by decide +kernel)
  · refine ⟨11,39,Or.inr (by decide +kernel),Seed.test38z4,by decide +kernel,?_⟩
    exact basic (M:=138) (by decide) ⟨73946,45455,1913,348,3562524,by decide +kernel⟩

lemma plan39 (p : 1 ≤ Z) (q : Z*(Z+3) < 39) : Plan 39 Z (Hazel.gate 39 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,40,Or.inl (by decide +kernel),Seed.test39z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75400) (m:=2464) (n:=579) (by decide +kernel)
  · refine ⟨4,40,Or.inr (by decide +kernel),Seed.test39z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2349) (n:=504) (by decide +kernel)
  · refine ⟨8,40,Or.inr (by decide +kernel),Seed.test39z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2236) (n:=352) (by decide +kernel)
  · refine ⟨12,40,Or.inr (by decide +kernel),Seed.test39z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1927) (n:=302) (by decide +kernel)

lemma plan40 (p : 1 ≤ Z) (q : Z*(Z+3) < 40) : Plan 40 Z (Hazel.gate 40 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,41,Or.inl (by decide +kernel),Seed.test40z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2488) (n:=530) (by decide +kernel)
  · refine ⟨4,41,Or.inr (by decide +kernel),Seed.test40z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2319) (n:=481) (by decide +kernel)
  · refine ⟨8,41,Or.inr (by decide +kernel),Seed.test40z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2188) (n:=344) (by decide +kernel)
  · refine ⟨12,41,Or.inr (by decide +kernel),Seed.test40z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1962) (n:=273) (by decide +kernel)

lemma plan41 (p : 1 ≤ Z) (q : Z*(Z+3) < 41) : Plan 41 Z (Hazel.gate 41 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,42,Or.inl (by decide +kernel),Seed.test41z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2435) (n:=512) (by decide +kernel)
  · refine ⟨4,42,Or.inr (by decide +kernel),Seed.test41z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2284) (n:=461) (by decide +kernel)
  · refine ⟨8,42,Or.inr (by decide +kernel),Seed.test41z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2142) (n:=335) (by decide +kernel)
  · refine ⟨12,42,Or.inr (by decide +kernel),Seed.test41z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1944) (n:=260) (by decide +kernel)
  · refine ⟨23,9,Or.inr (by decide +kernel),Seed.test41z5,by decide +kernel,?_⟩
    exact basic (M:=185) (by decide) ⟨73269,26087,1734,178,4637213,by decide +kernel⟩

lemma plan42 (p : 1 ≤ Z) (q : Z*(Z+3) < 42) : Plan 42 Z (Hazel.gate 42 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,43,Or.inl (by decide +kernel),Seed.test42z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2378) (n:=498) (by decide +kernel)
  · refine ⟨4,43,Or.inr (by decide +kernel),Seed.test42z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2247) (n:=443) (by decide +kernel)
  · refine ⟨7,43,Or.inr (by decide +kernel),Seed.test42z3,by decide +kernel,?_⟩
    exact old (L:=7) (A:=75000) (m:=2096) (n:=357) (by decide +kernel)
  · refine ⟨11,43,Or.inr (by decide +kernel),Seed.test42z4,by decide +kernel,?_⟩
    exact old (L:=11) (A:=75000) (m:=1908) (n:=269) (by decide +kernel)
  · refine ⟨20,43,Or.inr (by decide +kernel),Seed.test42z5,by decide +kernel,?_⟩
    exact basic (M:=190) (by decide) ⟨72789,30000,1707,193,4710652,by decide +kernel⟩

lemma plan43 (p : 1 ≤ Z) (q : Z*(Z+3) < 43) : Plan 43 Z (Hazel.gate 43 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,44,Or.inl (by decide +kernel),Seed.test43z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2322) (n:=486) (by decide +kernel)
  · refine ⟨4,44,Or.inr (by decide +kernel),Seed.test43z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2210) (n:=426) (by decide +kernel)
  · refine ⟨8,44,Or.inr (by decide +kernel),Seed.test43z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2056) (n:=320) (by decide +kernel)
  · refine ⟨11,44,Or.inr (by decide +kernel),Seed.test43z4,by decide +kernel,?_⟩
    exact old (L:=11) (A:=75000) (m:=1874) (n:=263) (by decide +kernel)
  · refine ⟨21,44,Or.inr (by decide +kernel),Seed.test43z5,by decide +kernel,?_⟩
    exact old (L:=21) (A:=75000) (m:=1623) (n:=187) (by decide +kernel)

lemma plan44 (p : 1 ≤ Z) (q : Z*(Z+3) < 44) : Plan 44 Z (Hazel.gate 44 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,45,Or.inl (by decide +kernel),Seed.test44z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2270) (n:=474) (by decide +kernel)
  · refine ⟨4,45,Or.inr (by decide +kernel),Seed.test44z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2163) (n:=415) (by decide +kernel)
  · refine ⟨8,45,Or.inr (by decide +kernel),Seed.test44z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=2015) (n:=313) (by decide +kernel)
  · refine ⟨12,45,Or.inr (by decide +kernel),Seed.test44z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1841) (n:=246) (by decide +kernel)
  · refine ⟨22,45,Or.inr (by decide +kernel),Seed.test44z5,by decide +kernel,?_⟩
    exact old (L:=22) (A:=75000) (m:=1654) (n:=164) (by decide +kernel)

lemma plan45 (p : 1 ≤ Z) (q : Z*(Z+3) < 45) : Plan 45 Z (Hazel.gate 45 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,46,Or.inl (by decide +kernel),Seed.test45z1,by decide +kernel,?_⟩
    exact old (L:=4) (A:=75000) (m:=2219) (n:=463) (by decide +kernel)
  · refine ⟨4,46,Or.inr (by decide +kernel),Seed.test45z2,by decide +kernel,?_⟩
    exact old (L:=5) (A:=75000) (m:=2117) (n:=406) (by decide +kernel)
  · refine ⟨8,46,Or.inr (by decide +kernel),Seed.test45z3,by decide +kernel,?_⟩
    exact old (L:=8) (A:=75000) (m:=1976) (n:=306) (by decide +kernel)
  · refine ⟨12,46,Or.inr (by decide +kernel),Seed.test45z4,by decide +kernel,?_⟩
    exact old (L:=12) (A:=75000) (m:=1808) (n:=242) (by decide +kernel)
  · refine ⟨22,46,Or.inr (by decide +kernel),Seed.test45z5,by decide +kernel,?_⟩
    exact old (L:=22) (A:=75000) (m:=1629) (n:=161) (by decide +kernel)

lemma checked (hr : 35 ≤ r) (ur : r < 46) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Hazel.gate r Z) := by
  interval_cases r
  · exact plan35 p q
  · exact plan36 p q
  · exact plan37 p q
  · exact plan38 p q
  · exact plan39 p q
  · exact plan40 p q
  · exact plan41 p q
  · exact plan42 p q
  · exact plan43 p q
  · exact plan44 p q
  · exact plan45 p q
theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 35 ≤ r) (ur : r < 46) : False := by
  have lo := M.lo
  have rp : (35:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02222 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤45 by exact_mod_cast (show r ≤ 45 by omega)])
  have ud : δ ≤ 0.02858 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Hazel.first M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem thirtyFive (r : ℕ) (hr : 35 ≤ r) (ur : r < 46) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Elm

end
end Packet617

end Bounty
