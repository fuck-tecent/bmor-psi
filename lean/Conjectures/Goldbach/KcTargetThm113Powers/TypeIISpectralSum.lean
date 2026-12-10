import Conjectures.Goldbach.KcTargetThm113Powers.TypeIIRanges
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BoxModes
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.CentralBoxes

namespace GoldbachPreparation.TypeIIBoxes
open Classical Finset Filter TypeICombined GoldbachPowers113
noncomputable section

def centerBoxTerm (N a b u v : ℕ) (g c : ℕ → ℂ) (d r : ℕ) : ℂ :=
  if N ≤ 4*(d*r) ∧ 4*(d*r) ≤ 3*N then boxTerm N a b u v g c d r else 0

private theorem clip_eq {N a b x y n : ℕ} (g : ℕ → ℂ) (hs : n∈Ioc a b) (hb : n∈Ioc x y) :
    clipped N a b g n=clipped N x y g n := by
  simp only [clipped,supported,(mem_Ioc.mp hs).1,(mem_Ioc.mp hs).2,(mem_Ioc.mp hb).1,(mem_Ioc.mp hb).2,
    true_and]

theorem centerBoxTerm_on_side {N a b u v d r : ℕ} (g c : ℕ → ℂ)
    (hd : d∈Ioc (Ucut N) N) (hr : r∈Ioc (Vcut N) N) (hd' : d∈Ioc a b) (hr' : r∈Ioc u v) :
    centerBoxTerm N (Ucut N) N (Vcut N) N g c d r = centerBoxTerm N a b u v g c d r := by
  unfold centerBoxTerm boxTerm
  rw [clip_eq muC hd hd',clip_eq g hr hr']

/-- The central Vaughan ranges are covered by actual spectral boxes. Their
single logarithmic multiplicity reduces the exponent 1.09 to 0.09. -/
theorem center_spectral_sum : ∀ᶠ N : ℕ in atTop, ∀ (K : ℝ), 0≤K → ∀ (g c : ℕ → ℂ),
    (∀ a b u v : ℕ, b≤N → v≤N → KcThm26.Ranges N (3/100) (1/32) a u a b u v →
      ‖∑ d∈Ioc a b,∑ r∈Ioc u v,centerBoxTerm N a b u v g c d r‖ ≤
        K*N*(Real.log (N:ℝ))^(-(109/100):ℝ)) →
    ‖∑ d∈Ioc (Ucut N) N,∑ r∈Ioc (Vcut N) N,centerBoxTerm N (Ucut N) N (Vcut N) N g c d r‖ ≤
      (256*(1/Real.log 2+1)*K)*N*(Real.log (N:ℝ))^(-(9/100):ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [spectral_ranges,hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N hs hL hN
  intro K hK g c hb
  let L := Real.log (N:ℝ)
  change 1≤L at hL
  have hp : 0<L := by linarith
  have hπ : L/Real.log 2+1 ≤ (1/Real.log 2+1)*L := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]; linarith
  have hb' (p : Box) (hp : p∈boxes N) :
      ‖∑ d∈side (Ucut N) N p.1,∑ r∈side (Vcut N) N p.2,centerBoxTerm N (Ucut N) N (Vcut N) N g c d r‖ ≤
      K*N*L^(-(109/100):ℝ) := by
    obtain ⟨hd,hr,hp'⟩ := hs p hp
    have he : (∑ d∈side (Ucut N) N p.1,∑ r∈side (Vcut N) N p.2,centerBoxTerm N (Ucut N) N (Vcut N) N g c d r) =
      ∑ d∈side (Ucut N) N p.1,∑ r∈side (Vcut N) N p.2,centerBoxTerm N
        (leftEnd (Ucut N) p.1) (rightEnd N p.1) (leftEnd (Vcut N) p.2) (rightEnd N p.2) g c d r := by
      apply sum_congr rfl; intro d hd'
      apply sum_congr rfl; intro r hr'
      exact centerBoxTerm_on_side g c (mem_filter.mp hd').1 (mem_filter.mp hr').1 (hd ▸ hd') (hr ▸ hr')
    rw [he,hd,hr]
    exact hb _ _ _ _ (min_le_left ..) (min_le_left ..) hp'
  have hsum := sum_norm_le hN (centerBoxTerm N (Ucut N) N (Vcut N) N g c)
    (fun _ _ _ _ hn => ite_eq_right hn) (by positivity) hb'
  apply hsum.trans
  change 256*(L/Real.log 2+1)*(K*N*L^(-(109/100):ℝ)) ≤ _
  calc _ ≤ 256*((1/Real.log 2+1)*L)*(K*N*L^(-(109/100):ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) (by positivity)
       _ = (256*(1/Real.log 2+1)*K)*N*(L*L^(-(109/100):ℝ)) := by ring
       _ = _ := by
         congr 1
         conv_lhs => lhs; rw [←Real.rpow_one L]
         rw [←Real.rpow_add hp]; norm_num [L]

theorem seven_mark_cap : ∀ᶠ N : ℕ in atTop, ∀ a, 1≤a → a≤N → KcThm26.InA N 7 (markLam N) a →
    2≤a ∧ (a:ℝ) ≤ (Real.log (N:ℝ))^(6300000000:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [family_seven,hl.eventually_ge_atTop 1,eventually_ge_atTop (3:ℕ)] with N hF hL hN
  intro a ha _ hA
  have hd : ∀ i j : Fin 7, i≠j → Disjoint (KcThm26.markSet N 7 (markLam N) i) (KcThm26.markSet N 7 (markLam N) j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF (by norm_num) hN hij
  obtain ⟨f,hf,hfa⟩ := (KcThm26.MinRed.inA_iff_prod hd a).mp hA
  have hmark (i : Fin 7) := KcThm26.MinRed.mem_markSet.mp (hf i)
  have hlow := (hmark 0).2.1.two_le.trans (Nat.le_of_dvd ha (hfa ▸ dvd_prod_of_mem f (mem_univ 0)))
  refine ⟨hlow,?_⟩
  let L := Real.log (N:ℝ)
  change 1≤L at hL
  have hp := zero_lt_one.trans_le hL
  let e (i : Fin 7) := 2*(7:ℝ)^(i:ℕ)*(91105/4)
  have hup (i : Fin 7) : (f i:ℝ) ≤ L^(e i) := by
    apply (hmark i).2.2.2.2.trans
    rw [Real.rpow_def_of_pos hp]
    apply le_of_eq; congr 1
    simp only [markLam,Nat.add_sub_cancel,e,L]; ring
  rw [hfa,Nat.cast_prod]
  calc _ ≤ ∏ i : Fin 7,L^(e i) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hup i)
       _ = L^(∑ i : Fin 7,e i) := (Real.rpow_sum_of_pos hp ..).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [e,Fin.sum_univ_succ,Fin.val_succ])

theorem center_sum_of_moment (hmo : GoldbachPowers113.sevenMoment) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ g : ℕ → ℂ, (∀ n≤N, ‖g n‖ ≤ Real.log N) →
      ‖∑ d∈Ioc (Ucut N) N,∑ r∈Ioc (Vcut N) N,centerBoxTerm N (Ucut N) N (Vcut N) N g primeLog d r‖ ≤
        C*N*(Real.log (N:ℝ))^(-(9/100):ℝ) := by
  obtain ⟨K,hK,hboxes⟩ := central_boxes hmo
  refine ⟨256*(1/Real.log 2+1)*K,by positivity,?_⟩
  filter_upwards [hboxes,seven_mark_cap,center_spectral_sum] with N hb hc hs
  intro g hg
  exact hs K hK.le g primeLog (fun a b u v _ hv hr => hb hc a b u v hr g (fun n hn => hg n ((mem_Ioc.mp hn).2.trans hv)))

end
end GoldbachPreparation.TypeIIBoxes
