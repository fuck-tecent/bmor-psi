import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctEstimate

noncomputable section
namespace Goldbach.Octic
open Filter Real
open OAI.NumberTheory.Vojta.Unbounded.Four

variable (u : Ultrafilter ℕ) (s : ℕ → Solution)

theorem growth (h : ∀ n, n < (s n).d ^ (s n).k) (hu : u.toFilter ≤ atTop)
    (A : ℝ) : ∀ᶠ n in u.toFilter, A < hgt ((s n).pt (s n).k true) := by
  have big : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(big.eventually (eventually_gt_atTop A)).filter_mono hu,
    (eventually_gt_atTop 0).filter_mono hu] with n hn hn'
  rw [Solution.pt_height,← log_pow,← Nat.cast_pow]
  exact lt_trans hn (log_lt_log (by exact_mod_cast hn') (by exact_mod_cast h n))

theorem split_k :
    ∃ (m : ℕ) (j : ℕ → ℕ), (m = 1 ∨ 9 ≤ m) ∧
      (∀ᶠ n in u.toFilter, j n * m = (s n).k) ∧
      ∀ c : ℝ, (m = 1 ∨ c = 1/8) → ∀ᶠ n in u.toFilter, 36*c ≤ 8*j n := by
  by_cases fixed : ∃ k, ∀ᶠ n in u.toFilter, (s n).k = k
  · obtain ⟨m,hm⟩ := fixed
    obtain ⟨n,hn⟩ := hm.exists
    have hk : 9 ≤ m := hn ▸ (s n).hk
    refine ⟨m,fun _ => 1,Or.inr hk,hm.mono (fun _ h => by simp [h]),fun c hc => ?_⟩
    have ec := hc.resolve_left (by omega)
    exact Eventually.of_forall (fun _ => by norm_num [ec])
  refine ⟨1,fun n => (s n).k,Or.inl rfl,Eventually.of_forall (fun _ => mul_one _),?_⟩
  intro c _
  obtain ⟨N,hN⟩ := exists_nat_gt (36*c)
  have high : ∀ᶠ n in u.toFilter, ∀ k ∈ Finset.range N, (s n).k ≠ k := by
    refine (eventually_all_finset _).mpr fun k _ => ?_
    exact (u.em (fun n => (s n).k = k)).resolve_left (fun t => fixed ⟨k,t⟩)
  filter_upwards [high] with n hn
  have hk : N ≤ (s n).k := le_of_not_gt (fun h => hn _ (Finset.mem_range.mpr h) rfl)
  have hb : (N:ℝ) ≤ (s n).k := by exact_mod_cast hk
  linarith [Nat.cast_nonneg (α := ℝ) N]

theorem contradiction_of_growth
    (h : ∀ A : ℝ, ∀ᶠ n in u.toFilter, A < hgt ((s n).pt (s n).k true)) : False := by
  have := functionFieldTheory
  obtain ⟨m,j,hm,ej,hj⟩ := split_k u s
  have mp : 0 < m := by omega
  let f := fun n => (s n).ratio (j n) (s n).a
  let g := fun n => (s n).ratio (j n) (s n).b
  let l := fun n => (s n).ratio (j n) (s n).c
  have height (A : ℝ) : ∀ᶠ n in u.toFilter, A < hgt ((s n).pt (j n) false) := by
    filter_upwards [ej,h (A*m)] with n e H
    rw [Solution.pt_height, ← e,Nat.cast_mul,mul_right_comm] at H
    rw [Solution.pt_height]
    exact lt_of_mul_lt_mul_right H (by positivity)
  obtain ⟨p,hp,B,hB⟩ := polynomial
  refine on_curve u f g l mp (ej.mono fun n e => (s n).shape _ e) ?_ p hp ?_ ?_
  · intro a b c habc
    obtain ⟨n,⟨ha,hb,hc⟩,hn⟩ := (habc.and (height (hgt ![1,a,b,c]))).exists
    change hgt ![1,a,b,c] < hgt ![1,f n,g n,l n] at hn
    rw [ha,hb,hc] at hn
    exact lt_irrefl _ hn
  · filter_upwards [ej,h B] with n e H
    unfold f g
    rw [(s n).ratio_pow (j n) e, (s n).ratio_pow (j n) e]
    exact hB _ H
  · intro F _ _ _ x y z sh nc gen pts
    obtain ⟨c,hc,cc,A,hA⟩ := curve_bound hm sh nc gen
    obtain ⟨n,⟨P,hP⟩,H,H'⟩ := (pts.and ((height (9*A)).and (hj c cc))).exists
    change P.res ∘ ![1,x,y,z] = (s n).pt (j n) false at hP
    have mem (i) : P.res (![1,x,y,z] i) ∈ Q := by
      rw [← Function.comp_apply (f := P.res), hP]
      exact (s n).pt_mem _ _ _
    have upper := hA P mem
    rw [hP] at upper
    exact ((s n).excess false hc H' H).not_ge upper

theorem bound : ∃ B : ℕ, ∀ s : Solution, s.d^s.k ≤ B := by
  by_contra! h
  choose s hs using h
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact contradiction_of_growth u s (growth u s hs hu)

end Goldbach.Octic
