import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutStop
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad

/-! The top two primes control every ordered pair of dyadic labels.
We use the logarithmic bound from RoughSemiprimeJointTenth/RosserAllocation.lean,
Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI
noncomputable section
namespace Wang2.Cut

private theorem pair_stop {P : Layer} (hθ : P.Θ = 0.58) {k N : ℕ} (hk : 400000 ≤ k)
    (hu : N ≤ 2^k) {η : ℝ} {F : Finset ℕ} (hsub : F ⊆ P.primes η N)
    {a : Finset ℕ → Prop} (hf : First a (P.D false N) F)
    (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ F) (hpq : p ≠ q)
    (hle : Sort.bin k q ≤ Sort.bin k p) :
    Sort.bin k p + 3 * Sort.bin k q ≤ 0.58002 := by
  let u := F.max' hf.nonempty
  have huf : u ∈ F := F.max'_mem _
  have hne : (F.erase u).Nonempty := by
    by_cases he : p = u
    · exact ⟨q,mem_erase.mpr ⟨hpq.symm.trans_eq he,hq⟩⟩
    · exact ⟨p,mem_erase.mpr ⟨he,hp⟩⟩
  let v := (F.erase u).max' hne
  obtain ⟨hvu,hvf⟩ := mem_erase.mp (show v ∈ F.erase u from max'_mem _ _)
  have hcut : F.filter (v ≤ ·) = {u,v} := by
    ext n
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hn,hvn⟩
      by_cases h : n = u
      · exact Or.inl h
      · exact Or.inr (le_antisymm (le_max' _ _ (mem_erase.mpr ⟨h,hn⟩)) hvn)
    · rintro (rfl|rfl)
      · exact ⟨huf,le_max' _ _ hvf⟩
      · exact ⟨hvf,le_rfl⟩
  have hleg := hf.legal v hvf (by rw [hcut]; simp [hvu.symm])
  rw [hcut,prod_pair hvu.symm] at hleg
  have hD : (P.D false N : ℝ) ≤ (2^k : ℝ)^P.Θ :=
    (Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^P.Θ)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by linarith only [hθ]))
  have hpos : ∀ i : Fin 2, 0 < ![u,v] i := by
    intro i
    fin_cases i
    · exact (band_info (hsub huf)).1.pos
    · exact (band_info (hsub hvf)).1.pos
  have h2 := JointTenth.Sort.prefix_log_bound (x := ![u,v]) hk hpos hD univ 1
    (by simpa only [id_eq,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hleg)
  rw [Fin.sum_univ_two] at h2
  change Sort.bin k u + Sort.bin k v + 2 * Sort.bin k v ≤ P.Θ + 1/100000 at h2
  have hpu : Sort.bin k p ≤ Sort.bin k u := JointTenth.Sort.bin_mono k (le_max' _ _ hp)
  have hqv : Sort.bin k q ≤ Sort.bin k v := by
    by_cases he : q = u
    · exact hle.trans (JointTenth.Sort.bin_mono k
        (le_max' _ _ (mem_erase.mpr ⟨hpq.trans_eq he,hp⟩)))
    exact JointTenth.Sort.bin_mono k (le_max' _ _ (mem_erase.mpr ⟨he,hq⟩))
  linarith only [hθ,hpu,hqv,h2]

theorem fee_stop (P : Layer) (hθ : P.Θ = 0.58) :
    ∀ᶠ k : ℕ in atTop, ∀ {N : ℕ}, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η : ℝ}, 0 < η → η ≤ 1/10^10 → ∀ {F : Finset ℕ}, F ⊆ P.primes η N →
      First (Sort.allow k (Sort.guard P.Θ)) (P.D false N) F →
      Tail.Bad (P.primes η N) (Sort.bin k) phiWeight
        (fun s => lost (P.primes η N) (P.D false N) s * densityLimit P.z /
          rosserDensityProduct (P.primes η N)) F := by
  filter_upwards [stop P hθ.le,eventually_ge_atTop 400000] with k hs hk N hN hl hu η he hη F hsub hf
  refine ⟨hsub,hf.even,pair_stop hθ hk hu hsub hf,F.min' hf.nonempty,min'_mem _ _,
    fun q hq => JointTenth.Sort.bin_mono k (min'_le _ q hq),?_⟩
  have h := hs hN hl hu he hη hsub hf
  dsimp only at h ⊢
  rw [show P.Θ+2/100000 = 0.58002 by linarith only [hθ],
    show 2*P.Θ-1+2/10000 = 0.1602 by linarith only [hθ],
    show 249745/100000-4*P.Θ = 0.17745 by linarith only [hθ]] at h
  obtain ⟨ht,hΔ,hle,⟨ν,hν,hν',hbad⟩,hfee⟩ := h
  refine ⟨ht,hΔ,by linarith only [hle],⟨ν-3/100000,by linarith only [hν],
    by linarith only [hν'],hbad⟩,?_⟩
  have hpos : 0 < rosserDensityProduct (P.primes η N) := by
    apply prod_pos
    intro q hq
    have hq' : (2 : ℝ) < q := by exact_mod_cast (band_gt hq).2
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (q:ℝ)-1)).mpr (by linarith))
  rw [div_le_iff₀ hpos, mul_comm _ (rosserDensityProduct _)]
  exact hfee

end Wang2.Cut
end
