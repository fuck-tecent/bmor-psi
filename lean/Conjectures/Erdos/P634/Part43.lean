import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part23
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part27
import Conjectures.Erdos.P634.Part28
import Conjectures.Erdos.P634.Part30
import Conjectures.Erdos.P634.Part34
import Conjectures.Erdos.P634.Part40
import Conjectures.Erdos.P634.Part42

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_43_01
namespace Erdos634.Draft.ApexLegWord

open Erdos634.Geometry Erdos634.Placement Erdos634.TilePlacement Erdos634.WallEndpoints
  Erdos634.BridgeC Erdos634.BaseBetaWalkArith

variable {N : ℕ}

open Erdos634.SideWall Erdos634.Geometry.Dissection Erdos634.TilePlacement in

theorem leg_no_b (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hscalenef : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3) (dir : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v : Plane, (wallFun D.target k).linear v = 0 → dir v = 0 → v = 0)
    (hdirab : dir (D.target.pts k) ≤ dir (D.target.pts (k + 1)))
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|)
    (hN : 0 < N) (e0 f0 b0 : ℕ) (hef0 : e0 < f0) (hcop : Nat.Coprime e0 f0)
    (hb0 : b0 + e0 * e0 = f0 * f0)
    (hA : sideOpp D.model 0 = (e0 : ℝ) * f0)
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = (f0 : ℝ) ^ 2)
    (hLen : dist (D.target.pts k) (D.target.pts (k + 1)) = (f0 : ℝ) ^ 3) :
    ∀ q ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      dist ((D.tile q.1).pts q.2) ((D.tile q.1).pts (q.2 + 1)) ≠ sideOpp D.model 1 := by
  classical
  set g := wallFun D.target k with hgdef
  set a := D.target.pts k with hadef
  set b := D.target.pts (k + 1) with hbdef
  have hab : a ≠ b := by
    have h : ∀ x : Fin 3, x ≠ x + 1 := by decide
    exact Erdos634.TilePlacement.pts_ne D.target (h k)
  have hwall : ∀ y ∈ D.target.carrier, g y ≤ 0 := fun y hy => wallFun_le D.target k hy
  have hbase : segment ℝ a b ⊆ frontier D.target.carrier := by
    intro y hy
    exact edge_subset_frontier D.target k (by rw [Tri.edge]; exact hy)
  have hline : ∀ y ∈ segment ℝ a b, g y = 0 := by
    intro y hy
    exact wallFun_eq_zero D.target k (by rw [Tri.edge]; exact hy)
  have hface : ∀ y ∈ D.target.carrier, g y = 0 → y ∈ segment ℝ a b := by
    intro y hy h0
    have := wallFun_face D.target k hy h0
    rw [Tri.edge] at this
    exact this
  obtain ⟨pc, hpcmem, hpceq⟩ := congruentDissection_gammatrap hN D α β γ hαβ hαγ hαπ hα0 hβγ hβπ
    hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird hcornerbase
    hcornerapex
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g 0 dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
      rw [hiso _ _ hwm.1 hwm.2]
      show |dir ((D.tile (E m).1).pts (E m).2) - dir ((D.tile (E m).1).pts ((E m).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E m)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m)
            = min (dir ((D.tile (E m).1).pts (E m).2)) (dir ((D.tile (E m).1).pts ((E m).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m)
            = max (dir ((D.tile (E m).1).pts (E m).2)) (dir ((D.tile (E m).1).pts ((E m).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E m).1).pts (E m).2))
          (dir ((D.tile (E m).1).pts ((E m).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [← hdist, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2 :=
    ⟨hscalenef 0 1 (by decide), hscalenef 0 2 (by decide), hscalenef 1 2 (by decide)⟩
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2
    (fun j hj => by
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
        = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
      rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj])
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  set PcL := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card with hPcdef
  set QcL := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card with hQcdef
  set RcL := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card with hRcdef
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  have heq : dist a b = PcL * sideOpp D.model 0 + QcL * sideOpp D.model 1 + RcL * sideOpp D.model 2 := by
    rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
    rw [abs_of_nonpos (by linarith)]
    rw [← hchain, hRb, hL0]
    ring

  have hcast : PcL * (e0 * f0) + QcL * b0 + RcL * (f0 * f0) = f0 * f0 * f0 := by
    have hr : ((PcL * (e0 * f0) + QcL * b0 + RcL * (f0 * f0) : ℕ) : ℝ)
        = ((f0 * f0 * f0 : ℕ) : ℝ) := by
      rw [hA, hB, hC, hLen] at heq
      push_cast
      linear_combination -heq
    exact_mod_cast hr
  have hnc1 : 1 ≤ RcL := by
    obtain ⟨ic, hiclt, hiceq⟩ := hsurj pc hpcmem
    subst hiceq
    apply Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 2) ic
      (Finset.mem_range.mpr hiclt)
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E ic)).mp hpcmem
    have hdist : dist ((D.tile (E ic).1).pts (E ic).2) ((D.tile (E ic).1).pts ((E ic).2 + 1))
        = R ic - L ic := by
      rw [hiso _ _ hwm.1 hwm.2]
      show |dir ((D.tile (E ic).1).pts (E ic).2) - dir ((D.tile (E ic).1).pts ((E ic).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E ic)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E ic)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E ic)
            = min (dir ((D.tile (E ic).1).pts (E ic).2))
                (dir ((D.tile (E ic).1).pts ((E ic).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E ic)
            = max (dir ((D.tile (E ic).1).pts (E ic).2))
                (dir ((D.tile (E ic).1).pts ((E ic).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E ic).1).pts (E ic).2))
          (dir ((D.tile (E ic).1).pts ((E ic).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [← hdist, hpceq]

  have hQc0 : QcL = 0 := Erdos634.SideNoB.side_no_b_uncond hcop hef0 hb0 hcast hnc1
  intro q hq hqb
  obtain ⟨iq, hiqlt, hiqeq⟩ := hsurj q hq
  subst hiqeq
  have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E iq)).mp hq
  have hdist : dist ((D.tile (E iq).1).pts (E iq).2) ((D.tile (E iq).1).pts ((E iq).2 + 1))
      = R iq - L iq := by
    rw [hiso _ _ hwm.1 hwm.2]
    show |dir ((D.tile (E iq).1).pts (E iq).2) - dir ((D.tile (E iq).1).pts ((E iq).2 + 1))|
      = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E iq)
        - Erdos634.OrientBridge.edgePos D.toDissection dir (E iq)
    rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E iq)
          = min (dir ((D.tile (E iq).1).pts (E iq).2))
              (dir ((D.tile (E iq).1).pts ((E iq).2 + 1)))
        from rfl,
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E iq)
          = max (dir ((D.tile (E iq).1).pts (E iq).2))
              (dir ((D.tile (E iq).1).pts ((E iq).2 + 1)))
        from rfl]
    rcases le_total (dir ((D.tile (E iq).1).pts (E iq).2))
        (dir ((D.tile (E iq).1).pts ((E iq).2 + 1))) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have hmemQ : iq ∈ (Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_range.mpr hiqlt, by rw [← hdist]; exact hqb⟩
  have : 0 < QcL := Finset.card_pos.mpr ⟨iq, hmemQ⟩
  omega

open Erdos634.SideWall Erdos634.Draft.ApexPlacement Erdos634.Draft.CornerAdjacency

theorem coord_line_zero (T : Tri) {j a b : Fin 3} (ha : j ≠ a) (hb : j ≠ b) (t : ℝ) :
    T.basis.coord j (T.pts a + t • (T.pts b - T.pts a)) = 0 := by
  have : T.pts a + t • (T.pts b - T.pts a) = AffineMap.lineMap (T.pts a) (T.pts b) t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [this, AffineMap.apply_lineMap, Erdos634.Draft.NearBaseVertex.coord_other T ha,
    Erdos634.Draft.NearBaseVertex.coord_other T hb, AffineMap.lineMap_same_apply]

theorem hdirab_dirFun (T : Tri) (k : Fin 3) :
    (dirFun T k).linear (T.pts k) ≤ (dirFun T k).linear (T.pts (k + 1)) := by
  have h1 : (dirFun T k).linear (T.pts (k + 1)) - (dirFun T k).linear (T.pts k)
      = dirFun T k (T.pts (k + 1)) - dirFun T k (T.pts k) := by
    rw [← map_sub, ← vsub_eq_sub, AffineMap.linearMap_vsub, vsub_eq_sub]
  have h2 : dirFun T k (T.pts (k + 1)) - dirFun T k (T.pts k) = sideOpp T (k + 2) := by
    show sideOpp T (k + 2) * T.basis.coord (k + 1) (T.pts (k + 1))
      - sideOpp T (k + 2) * T.basis.coord (k + 1) (T.pts k) = sideOpp T (k + 2)
    rw [Erdos634.Draft.NearBaseVertex.coord_self,
      Erdos634.Draft.NearBaseVertex.coord_other T (show k + 1 ≠ k by fin_cases k <;> decide)]
    ring
  have hpos : 0 ≤ sideOpp T (k + 2) := dist_nonneg
  linarith

theorem flank_edge {T : Tri} {m : Fin 3} {x U W : Plane} (hm : T.pts m = x)
    (h : IsFlankPair T m x U W) :
    ∃ j : Fin 3, (T.pts j = x ∧ T.pts (j + 1) = x + U) ∨
      (T.pts j = x + U ∧ T.pts (j + 1) = x) := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨m, Or.inl ⟨hm, by abel⟩⟩
  · refine ⟨m + 2, Or.inr ⟨by abel, ?_⟩⟩
    rw [show m + 2 + 1 = m by fin_cases m <;> rfl]; exact hm

theorem leg_flank_c_side (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e < f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k' : Fin 3)
    (hcornerbase : cornerAngle (D.target.pts (k' + 1)) (D.target.pts k')
      (D.target.pts (k' + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k' + 1 + 1)) (D.target.pts (k' + 1))
      (D.target.pts (k' + 1 + 2)) = 3 * α)
    (hLen : dist (D.target.pts k') (D.target.pts (k' + 1)) = (f : ℝ) ^ 3)
    {i : Fin N} {m : Fin 3} {U W : Plane} {S : ℝ}
    (hm : (D.tile i).pts m = D.target.pts (k' + 1))
    (hUW : IsFlankPair (D.tile i) m (D.target.pts (k' + 1)) U W)
    (hS : 0 < S) (hU : D.target.pts k' - D.target.pts (k' + 1) = S • U) :
    ‖U‖ = (f : ℝ) ^ 2 := by
  classical
  obtain ⟨hαβ, hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hγπ, hγ0, -, -, -⟩ := angle_facts hAng
  have hN : 0 < N := Fin.pos i
  obtain ⟨hab, hac, hbc⟩ := HalfTurnR3R4Glue.sides_distinct hco he hef
  have h01 : sideOpp D.model 0 ≠ sideOpp D.model 1 := by rw [hM.hs0, hM.hs1]; exact hab
  have h02 : sideOpp D.model 0 ≠ sideOpp D.model 2 := by rw [hM.hs0, hM.hs2]; exact hac
  have h12 : sideOpp D.model 1 ≠ sideOpp D.model 2 := by rw [hM.hs1, hM.hs2]; exact hbc
  have hscalene : ∀ j j' : Fin 3, j ≠ j' → sideOpp D.model j ≠ sideOpp D.model j' := by
    intro j j' hjj'
    fin_cases j <;> fin_cases j' <;> first | exact absurd rfl hjj' | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
  have hee : e * e ≤ f * f := Nat.mul_le_mul hef.le hef.le
  have hthirdD : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k') 0,
      wallFun D.target k' ((D.tile p.1).pts (p.2 + 2)) < 0 :=
    hthird_general D.toDissection (wallFun D.target k') 0 (wallFun_linear_ne_zero D.target k')
      (fun y hy => by simpa using wallFun_le D.target k' hy)
  have hnob := leg_no_b D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 Real.pi_ne_zero hAng.hγdef
    hAng.hrel hAng.hirr hscalene hM.hα' hM.hβ' hM.hγ' k' (dirFun D.target k').linear
    (hker_wallFun D.target k') (hdirab_dirFun D.target k') hthirdD hcornerbase hcornerapex
    (hiso_wallFun' D.target k') hN e f (f * f - e * e) hef hco (Nat.sub_add_cancel hee)
    hM.hs0 (by rw [hM.hs1]; push_cast [Nat.cast_sub hee]; ring) hM.hs2 hLen
  
  set A := D.target.pts (k' + 1) with hAdef
  have hS' : 0 < S⁻¹ := inv_pos.mpr hS
  have hUe : A + U = A + S⁻¹ • (D.target.pts k' - A) := by
    rw [hU, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
  have hgA : wallFun D.target k' A = 0 := by
    simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
    exact Erdos634.Draft.NearBaseVertex.coord_other D.target
      (show k' + 2 ≠ k' + 1 by fin_cases k' <;> decide)
  have hgU : wallFun D.target k' (A + U) = 0 := by
    rw [hUe]
    simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
    exact coord_line_zero D.target (show k' + 2 ≠ k' + 1 by fin_cases k' <;> decide)
      (show k' + 2 ≠ k' by fin_cases k' <;> decide) _
  obtain ⟨j, hj⟩ := flank_edge hm hUW
  have hq : ((i, j) : Fin N × Fin 3) ∈
      Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k') 0 := by
    rw [Erdos634.BaseChain.mem_wallList]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only; rw [h1]; exact hgA, by simp only; rw [h2]; exact hgU⟩
    · exact ⟨by simp only; rw [h1]; exact hgU, by simp only; rw [h2]; exact hgA⟩
  have hlen : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = ‖U‖ := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, dist_comm, dist_eq_norm, add_sub_cancel_left]
    · rw [h1, h2, dist_eq_norm, add_sub_cancel_left]
  have hnb := hnob (i, j) hq
  simp only at hnb
  rw [hlen] at hnb
  
  obtain ⟨-, -, -, -, -, -, -, hAt⟩ :=
    apex_three_tiles D hAng hM.hα' hM.hβ' hM.hγ' (k' + 1) hcornerapex
  have hAmem : A ∈ (D.tile i).carrier := by
    rw [← hm]; exact subset_convexHull ℝ _ (Set.mem_range_self m)
  have hi := (hAt i hAmem).1
  have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hf0 : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have ha0 : (e : ℝ) * f ≠ 0 := mul_ne_zero he0.ne' hf0.ne'
  rcases flank_norms_bc D hM.hs0 hM.hs1 hM.hs2 ha0
      hAng hM.hα' hM.hβ' hM.hγ' (k' + 1) hcornerapex hm hUW hi with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd (h1.trans hM.hs1.symm) hnb
  · exact h1

theorem legFlanksC_m1 (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e < f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (hβ1 : cornerAngle (D.target.pts (k + 2)) (D.target.pts (k + 1)) (D.target.pts k) = β)
    (hβ2 : cornerAngle (D.target.pts k) (D.target.pts (k + 2)) (D.target.pts (k + 1)) = β)
    (hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3)
    (hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3) :
    LegFlanksC D k ((f : ℝ) ^ 2) := by
  classical
  intro i m U W l S hm hUW hl hS hU
  have e1 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have e2 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  have e3 : k + 2 + 1 + 1 = k + 1 := by fin_cases k <;> rfl
  have e4 : k + 2 + 1 + 2 = k + 2 := by fin_cases k <;> rfl
  have e5 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e6 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have hl' : l = k + 1 ∨ l = k + 2 := by
    fin_cases k <;> fin_cases l <;> simp_all
  rcases hl' with rfl | rfl
  · 
    let σ : Equiv.Perm (Fin 3) := Equiv.swap k (k + 1)
    let D' : CongruentDissection N :=
      { toDissection := Erdos634.NormalPosition.relabelTarget D.toDissection σ
        model := D.model
        tiles_congruent := D.tiles_congruent }
    have hp0 : D'.target.pts k = D.target.pts (k + 1) := by
      show D.target.pts (σ k) = _; simp [σ]
    have hp1 : D'.target.pts (k + 1) = D.target.pts k := by
      show D.target.pts (σ (k + 1)) = _; simp [σ]
    have hp2 : D'.target.pts (k + 2) = D.target.pts (k + 2) := by
      show D.target.pts (σ (k + 2)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by fin_cases k <;> decide) (by fin_cases k <;> decide)]
    have hM' : HalfTurnR3R4Glue.ModelDataE D' e f α β γ :=
      ⟨hM.hs0, hM.hs1, hM.hs2, hM.hα', hM.hβ', hM.hγ'⟩
    have hb' : cornerAngle (D'.target.pts (k + 1)) (D'.target.pts k) (D'.target.pts (k + 2))
        = β := by
      rw [hp0, hp1, hp2, cornerAngle, EuclideanGeometry.angle_comm]; exact hβ1
    have ha' : cornerAngle (D'.target.pts (k + 1 + 1)) (D'.target.pts (k + 1))
        (D'.target.pts (k + 1 + 2)) = 3 * α := by
      rw [e5, e6, hp1, hp2, hp0, cornerAngle, EuclideanGeometry.angle_comm]; exact hcorner
    have hL' : dist (D'.target.pts k) (D'.target.pts (k + 1)) = (f : ℝ) ^ 3 := by
      rw [hp0, hp1, dist_comm]; exact hleg1
    have hm' : (D'.tile i).pts m = D'.target.pts (k + 1) := by rw [hp1]; exact hm
    have hUW' : IsFlankPair (D'.tile i) m (D'.target.pts (k + 1)) U W := by rw [hp1]; exact hUW
    have hU' : D'.target.pts k - D'.target.pts (k + 1) = S • U := by rw [hp0, hp1]; exact hU
    exact leg_flank_c_side D' hco he hef hM' hAng k hb' ha' hL' hm' hUW' hS hU'
  · 
    have hb' : cornerAngle (D.target.pts (k + 2 + 1)) (D.target.pts (k + 2))
        (D.target.pts (k + 2 + 2)) = β := by rw [e1, e2]; exact hβ2
    have ha' : cornerAngle (D.target.pts (k + 2 + 1 + 1)) (D.target.pts (k + 2 + 1))
        (D.target.pts (k + 2 + 1 + 2)) = 3 * α := by rw [e3, e1]; exact hcorner
    have hL' : dist (D.target.pts (k + 2)) (D.target.pts (k + 2 + 1)) = (f : ℝ) ^ 3 := by
      rw [e1, dist_comm]; exact hleg2
    have hm' : (D.tile i).pts m = D.target.pts (k + 2 + 1) := by rw [e1]; exact hm
    have hUW' : IsFlankPair (D.tile i) m (D.target.pts (k + 2 + 1)) U W := by rw [e1]; exact hUW
    have hU' : D.target.pts (k + 2) - D.target.pts (k + 2 + 1) = S • U := by rw [e1]; exact hU
    exact leg_flank_c_side D hco he hef hM hAng (k + 2) hb' ha' hL' hm' hUW' hS hU'

theorem exists_hframe_m1 (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (hβ1 : cornerAngle (D.target.pts (k + 2)) (D.target.pts (k + 1)) (D.target.pts k) = β)
    (hβ2 : cornerAngle (D.target.pts k) (D.target.pts (k + 2)) (D.target.pts (k + 1)) = β)
    (hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3)
    (hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3)
    (hbase : dist (D.target.pts (k + 1)) (D.target.pts (k + 2))
      = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) :
    Nonempty (HalfTurnR3R4Glue.HFrame D e f α β γ) :=
  exists_hframe D hco he hef hM hAng k hcorner hleg1 hleg2 hbase
    (legFlanksC_m1 D hco he (by omega) hM hAng k hcorner hβ1 hβ2 hleg1 hleg2)

theorem exists_hframe_coords_m1 (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (hβ1 : cornerAngle (D.target.pts (k + 2)) (D.target.pts (k + 1)) (D.target.pts k) = β)
    (hβ2 : cornerAngle (D.target.pts k) (D.target.pts (k + 2)) (D.target.pts (k + 1)) = β)
    (hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3)
    (hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3)
    (hbase : dist (D.target.pts (k + 1)) (D.target.pts (k + 2))
      = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) :
    ∃ F : HalfTurnR3R4Glue.HFrame D e f α β γ, FrameCoords F :=
  exists_hframe_coords D hco he hef hM hAng k hcorner hleg1 hleg2 hbase
    (legFlanksC_m1 D hco he (by omega) hM hAng k hcorner hβ1 hβ2 hleg1 hleg2)

end Erdos634.Draft.ApexLegWord
end PackMod_43_01

section PackMod_43_02
namespace Erdos634.Geometry.CaseA.LemmaH

open Real

theorem pp_dvd : ∀ p v : ℕ, p.Prime → 0 < v → (p ^ v).totient ≤ 9 → p ^ v ∣ 5040 := by
  intro p v hp hv h
  rw [Nat.totient_prime_pow hp hv] at h
  have hp2 := hp.two_le
  have hp1 : p - 1 ≤ 9 := by
    have : 1 ≤ p ^ (v - 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hpv : p ^ (v - 1) ≤ 9 := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  have hv4 : v - 1 ≤ 3 := by
    by_contra hc
    have : 2 ^ (v - 1) ≤ p ^ (v - 1) := Nat.pow_le_pow_left hp2 _
    have : 2 ^ 4 ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp10 : p ≤ 10 := by omega
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hv4 hpv h
  interval_cases p <;> norm_num at hp <;> interval_cases w <;> revert hpv h <;> norm_num

theorem dvd_5040 {n : ℕ} (hn : 0 < n) (h : n.totient ≤ 9) : n ∣ 5040 := by
  refine (Nat.factorization_prime_le_iff_dvd hn.ne' (by norm_num)).mp fun p hp => ?_
  set v := n.factorization p
  rcases Nat.eq_zero_or_pos v with hv | hv
  · rw [hv]; exact Nat.zero_le _
  have hd : p ^ v ∣ n := Nat.ordProj_dvd n p
  have ht : (p ^ v).totient ≤ 9 :=
    le_trans (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)) h
  have h5 := pp_dvd p v hp hv ht
  have := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by norm_num)).mpr h5 p
  rwa [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at this

theorem totient_small : ∀ d ∈ Nat.divisors 5040, d.totient ≤ 9 → d ≤ 30 := by decide +kernel

theorem le_30 {n : ℕ} (hn : 0 < n) (h : n.totient ≤ 9) : n ≤ 30 :=
  totient_small n (Nat.mem_divisors.mpr ⟨dvd_5040 hn h, by norm_num⟩) h

theorem orderOf_I : orderOf Complex.I = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := orderOf_eq_prime_pow (x := Complex.I) (p := 2) (n := 1) (by norm_num) (by norm_num)
  simpa using this

theorem orderOf_negI : orderOf (-Complex.I) = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := orderOf_eq_prime_pow (x := -Complex.I) (p := 2) (n := 1) (by norm_num) (by norm_num)
  simpa using this

theorem orderOf_neg_of_two_mul {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hζ : orderOf ζ = 2 * m) : orderOf (-ζ) = m := by
  have hP : IsPrimitiveRoot ζ (2 * m) := hζ ▸ IsPrimitiveRoot.orderOf ζ
  have hm1 : ζ ^ m = -1 := (hP.pow (by omega) (by ring)).eq_neg_one_of_two_right
  rw [orderOf_eq_iff hm]
  refine ⟨?_, fun k hk hk0 hk1 => ?_⟩
  · rw [neg_pow, hm1, hodd.neg_one_pow]; ring
  · have h2 : ζ ^ (2 * k) = 1 := by
      have e : (-ζ) ^ (2 * k) = ζ ^ (2 * k) := Even.neg_pow ⟨k, by ring⟩ ζ
      rw [← e, pow_mul', hk1, one_pow]
    obtain ⟨c, hc⟩ := (hP.pow_eq_one_iff_dvd (2 * k)).mp h2
    have : m ∣ k := ⟨c, by rw [mul_assoc] at hc; omega⟩
    exact absurd (Nat.le_of_dvd hk0 this) (by omega)

theorem theta_form {θ : ℝ} (hq : ∃ q : ℚ, θ = q * Real.pi) (h0 : 0 < θ) (h2 : θ < Real.pi / 2) :
    0 < orderOf (Complex.exp (θ * Complex.I)) ∧ ∃ j : ℕ, 0 < j ∧
      4 * j < orderOf (Complex.exp (θ * Complex.I)) ∧
      θ * orderOf (Complex.exp (θ * Complex.I)) = 2 * Real.pi * j := by
  obtain ⟨q, rfl⟩ := hq
  set ζ := Complex.exp (((q : ℝ) * Real.pi : ℝ) * Complex.I)
  have hq' : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hpow : ζ ^ (2 * q.den) = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((2 * q.den : ℕ) : ℂ) * ((((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)
        = (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hq'
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I q.num
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * q.den, by positivity, hpow⟩
  have hn := hfin.orderOf_pos
  refine ⟨hn, ?_⟩
  set n := orderOf ζ
  have h1 : ζ ^ n = 1 := pow_orderOf_eq_one ζ
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨j, hj⟩ := h1
  have hjr : (q : ℝ) * Real.pi * n = 2 * Real.pi * j := by
    have := congrArg Complex.im hj
    simp at this
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hj0 : (0 : ℝ) < j := by
    have : 0 < (q : ℝ) * Real.pi * n := by positivity
    nlinarith [Real.pi_pos]
  have hj4 : (4 : ℝ) * j < n := by
    have : (q : ℝ) * Real.pi * n < Real.pi / 2 * n := by nlinarith
    nlinarith [Real.pi_pos]
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj0
  have hjn : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hjz.le
  refine ⟨j.toNat, by omega, ?_, ?_⟩
  · have h4 : ((4 * j.toNat : ℕ) : ℝ) < n := by push_cast; rw [hjn]; exact hj4
    exact_mod_cast h4
  · rw [hjn]; exact_mod_cast hjr

theorem exc_list : ∀ n ≤ 30, ((4 ∣ n ∧ n.totient ≤ 9) ∨ n.totient ≤ 4) →
    n ∈ [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24] := by decide +kernel

theorem hcore_of_eq {θ a : ℝ} (h : HCore a) (e : θ = a) : HCore θ := e ▸ h

theorem exc_finish (hexc : HCore (Real.pi / 8) ∧ HCore (Real.pi / 12) ∧ HCore (Real.pi / 10) ∧
      HCore (Real.pi / 5))
    {θ : ℝ} {n j : ℕ} (hn : n ≤ 30) (hj0 : 0 < j) (hj : 4 * j < n)
    (hθ : θ * n = 2 * Real.pi * j) (hP : (4 ∣ n ∧ n.totient ≤ 9) ∨ n.totient ≤ 4) : HCore θ := by
  obtain ⟨h8, h12, h10, h5⟩ := hexc
  have c38 := hcore_compl h8
  have c512 := hcore_compl h12
  have c25 := hcore_compl h10
  have c310 := hcore_compl h5
  have c4 := core_pi_div_four
  have c6 := core_pi_div_six
  have c3 := core_pi_div_three
  have hjn : j < n := by omega
  have hmem := exc_list n hn hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases j <;> push_cast at hθ <;> (try omega) <;>
    first
    | exact hcore_of_eq h8 (by linarith) | exact hcore_of_eq h12 (by linarith)
    | exact hcore_of_eq h10 (by linarith) | exact hcore_of_eq h5 (by linarith)
    | exact hcore_of_eq c38 (by linarith) | exact hcore_of_eq c512 (by linarith)
    | exact hcore_of_eq c25 (by linarith) | exact hcore_of_eq c310 (by linarith)
    | exact hcore_of_eq c4 (by linarith) | exact hcore_of_eq c6 (by linarith)
    | exact hcore_of_eq c3 (by linarith)

theorem iQ_ne : (⟨Complex.I, I_mem⟩ : QI) ≠ 0 := fun h => Complex.I_ne_zero (congrArg Subtype.val h)

theorem totient_four_mul {m : ℕ} (hm : Odd m) : (4 * m).totient = 2 * m.totient := by
  rw [Nat.totient_mul (by
    show Nat.Coprime (2 ^ 2) m
    exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hm))]
  rfl

theorem hcore_rational (hexc : HCore (Real.pi / 8) ∧ HCore (Real.pi / 12) ∧ HCore (Real.pi / 10) ∧
      HCore (Real.pi / 5))
    {θ : ℝ} (hq : ∃ q : ℚ, θ = q * Real.pi) (h0 : 0 < θ) (h2 : θ < Real.pi / 2) : HCore θ := by
  obtain ⟨hn, j, hj0, hj4, hθ⟩ := theta_form hq h0 h2
  set ζ := Complex.exp (θ * Complex.I)
  set n := orderOf ζ with hn_def
  have hP : IsPrimitiveRoot ζ n := IsPrimitiveRoot.orderOf ζ
  by_cases hdiv : 4 ∣ n
  · by_cases h10 : 10 ≤ n.totient
    · exact hcore_of_primitive 1 one_ne_zero hn (by simpa using hP) h10
    · exact exc_finish hexc (le_30 hn (by omega)) hj0 hj4 hθ (Or.inl ⟨hdiv, by omega⟩)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | h
      · exact absurd ⟨t, by omega⟩ hdiv
      · exact h
    have hm0 : 0 < m := by omega
    have hneg : orderOf (-ζ) = m := orderOf_neg_of_two_mul hm0 hmodd (by omega)
    have hω : orderOf (Complex.I * ζ) = 4 * m := by
      have e : Complex.I * ζ = (-Complex.I) * (-ζ) := by ring
      rw [e, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, orderOf_negI, hneg]
      rw [orderOf_negI, hneg]
      show Nat.Coprime (2 ^ 2) m
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hmodd)
    have hφn : n.totient = m.totient := by
      rw [hm, ← two_mul]; exact Nat.totient_two_mul_of_odd hmodd
    by_cases h10 : 10 ≤ (4 * m).totient
    · have hpr := IsPrimitiveRoot.orderOf (Complex.I * ζ)
      rw [hω] at hpr
      exact hcore_of_primitive ⟨Complex.I, I_mem⟩ iQ_ne (by omega) hpr h10
    · rw [totient_four_mul hmodd] at h10
      exact exc_finish hexc (le_30 hn (by omega)) hj0 hj4 hθ (Or.inr (by omega))
  · have hω : orderOf (Complex.I * ζ) = 4 * n := by
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, orderOf_I]
      rw [orderOf_I]
      show Nat.Coprime (2 ^ 2) n
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd)
    by_cases h10 : 10 ≤ (4 * n).totient
    · have hpr := IsPrimitiveRoot.orderOf (Complex.I * ζ)
      rw [hω] at hpr
      exact hcore_of_primitive ⟨Complex.I, I_mem⟩ iQ_ne (by omega) hpr h10
    · rw [totient_four_mul hodd] at h10
      exact exc_finish hexc (le_30 hn (by omega)) hj0 hj4 hθ (Or.inr (by omega))

theorem lemmaH_rational (hexc : HCore (Real.pi / 8) ∧ HCore (Real.pi / 12) ∧
      HCore (Real.pi / 10) ∧ HCore (Real.pi / 5))
    {N : ℕ} (D : CongruentDissection N) {θ : ℝ} (hq : ∃ q : ℚ, θ = q * Real.pi) (hθ0 : 0 < θ)
    (hθ2 : θ < Real.pi / 2)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = θ) (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = θ) (hj : D.target.angleAt j = θ) :
    ¬ (N.Prime ∧ 5 ≤ N) :=
  lemmaH_conditional D hθ0 hθ2 (Or.inr (hcore_rational hexc hq hθ0 hθ2)) hpq hmp hmq hij hi hj

end Erdos634.Geometry.CaseA.LemmaH
end PackMod_43_02

section PackMod_43_03
namespace Erdos634.Draft.R1Frame

open Erdos634.Geometry Erdos634.Placement Erdos634.TilePlacement Erdos634.WallEndpoints
  Erdos634.BridgeC Erdos634.BaseBetaWalkArith
open Erdos634.SideWall Erdos634.Draft.ApexPlacement Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.ApexLegWord
open Erdos634.CertCoord Erdos634.Draft.NearBaseVertex

variable {N : ℕ}

theorem sides_distinct1 {e f : ℕ} (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f) :
    ((e : ℝ) * f ≠ (f : ℝ) ^ 2 - (e : ℝ) ^ 2) ∧ ((e : ℝ) * f ≠ (f : ℝ) ^ 2) ∧
      ((f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≠ (f : ℝ) ^ 2) := by
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hN : e * f + e ^ 2 = f ^ 2 := by
      have : ((e * f + e ^ 2 : ℕ) : ℝ) = ((f ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hdvd : e ∣ f ^ 2 := ⟨f + e, by rw [← hN]; ring⟩
    have he1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hco) hdvd
    subst he1
    have hf2 : 2 ≤ f := by omega
    nlinarith
  · have hf : (0 : ℝ) < f := by linarith
    have : (e : ℝ) = f := by
      have h' : (e : ℝ) * f = f * f := by rw [h]; ring
      exact mul_right_cancel₀ hf.ne' h'
    linarith
  · have : (e : ℝ) ^ 2 = 0 := by linarith
    have : (e : ℝ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith

theorem leg_flank_c_side1 (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k' : Fin 3)
    (hcornerbase : cornerAngle (D.target.pts (k' + 1)) (D.target.pts k')
      (D.target.pts (k' + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k' + 1 + 1)) (D.target.pts (k' + 1))
      (D.target.pts (k' + 1 + 2)) = 3 * α)
    (hLen : dist (D.target.pts k') (D.target.pts (k' + 1)) = (f : ℝ) ^ 3)
    {i : Fin N} {m : Fin 3} {U W : Plane} {S : ℝ}
    (hm : (D.tile i).pts m = D.target.pts (k' + 1))
    (hUW : IsFlankPair (D.tile i) m (D.target.pts (k' + 1)) U W)
    (hS : 0 < S) (hU : D.target.pts k' - D.target.pts (k' + 1) = S • U) :
    ‖U‖ = (f : ℝ) ^ 2 := by
  classical
  obtain ⟨hαβ, hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hγπ, hγ0, -, -, -⟩ := angle_facts hAng
  have hN : 0 < N := Fin.pos i
  obtain ⟨hab, hac, hbc⟩ := sides_distinct1 hco he hef
  have h01 : sideOpp D.model 0 ≠ sideOpp D.model 1 := by rw [hM.hs0, hM.hs1]; exact hab
  have h02 : sideOpp D.model 0 ≠ sideOpp D.model 2 := by rw [hM.hs0, hM.hs2]; exact hac
  have h12 : sideOpp D.model 1 ≠ sideOpp D.model 2 := by rw [hM.hs1, hM.hs2]; exact hbc
  have hscalene : ∀ j j' : Fin 3, j ≠ j' → sideOpp D.model j ≠ sideOpp D.model j' := by
    intro j j' hjj'
    fin_cases j <;> fin_cases j' <;> first | exact absurd rfl hjj' | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
  have hee : e * e ≤ f * f := Nat.mul_le_mul hef.le hef.le
  have hthirdD : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k') 0,
      wallFun D.target k' ((D.tile p.1).pts (p.2 + 2)) < 0 :=
    hthird_general D.toDissection (wallFun D.target k') 0 (wallFun_linear_ne_zero D.target k')
      (fun y hy => by simpa using wallFun_le D.target k' hy)
  have hnob := leg_no_b D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 Real.pi_ne_zero hAng.hγdef
    hAng.hrel hAng.hirr hscalene hM.hα' hM.hβ' hM.hγ' k' (dirFun D.target k').linear
    (hker_wallFun D.target k') (hdirab_dirFun D.target k') hthirdD hcornerbase hcornerapex
    (hiso_wallFun' D.target k') hN e f (f * f - e * e) hef hco (Nat.sub_add_cancel hee)
    hM.hs0 (by rw [hM.hs1]; push_cast [Nat.cast_sub hee]; ring) hM.hs2 hLen
  
  set A := D.target.pts (k' + 1) with hAdef
  have hS' : 0 < S⁻¹ := inv_pos.mpr hS
  have hUe : A + U = A + S⁻¹ • (D.target.pts k' - A) := by
    rw [hU, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
  have hgA : wallFun D.target k' A = 0 := by
    simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
    exact Erdos634.Draft.NearBaseVertex.coord_other D.target
      (show k' + 2 ≠ k' + 1 by fin_cases k' <;> decide)
  have hgU : wallFun D.target k' (A + U) = 0 := by
    rw [hUe]
    simp only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
    exact coord_line_zero D.target (show k' + 2 ≠ k' + 1 by fin_cases k' <;> decide)
      (show k' + 2 ≠ k' by fin_cases k' <;> decide) _
  obtain ⟨j, hj⟩ := flank_edge hm hUW
  have hq : ((i, j) : Fin N × Fin 3) ∈
      Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k') 0 := by
    rw [Erdos634.BaseChain.mem_wallList]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only; rw [h1]; exact hgA, by simp only; rw [h2]; exact hgU⟩
    · exact ⟨by simp only; rw [h1]; exact hgU, by simp only; rw [h2]; exact hgA⟩
  have hlen : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = ‖U‖ := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, dist_comm, dist_eq_norm, add_sub_cancel_left]
    · rw [h1, h2, dist_eq_norm, add_sub_cancel_left]
  have hnb := hnob (i, j) hq
  simp only at hnb
  rw [hlen] at hnb
  
  obtain ⟨-, -, -, -, -, -, -, hAt⟩ :=
    apex_three_tiles D hAng hM.hα' hM.hβ' hM.hγ' (k' + 1) hcornerapex
  have hAmem : A ∈ (D.tile i).carrier := by
    rw [← hm]; exact subset_convexHull ℝ _ (Set.mem_range_self m)
  have hi := (hAt i hAmem).1
  have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hf0 : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have ha0 : (e : ℝ) * f ≠ 0 := mul_ne_zero he0.ne' hf0.ne'
  rcases flank_norms_bc D hM.hs0 hM.hs1 hM.hs2 ha0
      hAng hM.hα' hM.hβ' hM.hγ' (k' + 1) hcornerapex hm hUW hi with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd (h1.trans hM.hs1.symm) hnb
  · exact h1

theorem legFlanksC_m1' (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (hβ1 : cornerAngle (D.target.pts (k + 2)) (D.target.pts (k + 1)) (D.target.pts k) = β)
    (hβ2 : cornerAngle (D.target.pts k) (D.target.pts (k + 2)) (D.target.pts (k + 1)) = β)
    (hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3)
    (hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3) :
    LegFlanksC D k ((f : ℝ) ^ 2) := by
  classical
  intro i m U W l S hm hUW hl hS hU
  have e1 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have e2 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  have e3 : k + 2 + 1 + 1 = k + 1 := by fin_cases k <;> rfl
  have e4 : k + 2 + 1 + 2 = k + 2 := by fin_cases k <;> rfl
  have e5 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e6 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have hl' : l = k + 1 ∨ l = k + 2 := by
    fin_cases k <;> fin_cases l <;> simp_all
  rcases hl' with rfl | rfl
  · 
    let σ : Equiv.Perm (Fin 3) := Equiv.swap k (k + 1)
    let D' : CongruentDissection N :=
      { toDissection := Erdos634.NormalPosition.relabelTarget D.toDissection σ
        model := D.model
        tiles_congruent := D.tiles_congruent }
    have hp0 : D'.target.pts k = D.target.pts (k + 1) := by
      show D.target.pts (σ k) = _; simp [σ]
    have hp1 : D'.target.pts (k + 1) = D.target.pts k := by
      show D.target.pts (σ (k + 1)) = _; simp [σ]
    have hp2 : D'.target.pts (k + 2) = D.target.pts (k + 2) := by
      show D.target.pts (σ (k + 2)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by fin_cases k <;> decide) (by fin_cases k <;> decide)]
    have hM' : HalfTurnR3R4Glue.ModelDataE D' e f α β γ :=
      ⟨hM.hs0, hM.hs1, hM.hs2, hM.hα', hM.hβ', hM.hγ'⟩
    have hb' : cornerAngle (D'.target.pts (k + 1)) (D'.target.pts k) (D'.target.pts (k + 2))
        = β := by
      rw [hp0, hp1, hp2, cornerAngle, EuclideanGeometry.angle_comm]; exact hβ1
    have ha' : cornerAngle (D'.target.pts (k + 1 + 1)) (D'.target.pts (k + 1))
        (D'.target.pts (k + 1 + 2)) = 3 * α := by
      rw [e5, e6, hp1, hp2, hp0, cornerAngle, EuclideanGeometry.angle_comm]; exact hcorner
    have hL' : dist (D'.target.pts k) (D'.target.pts (k + 1)) = (f : ℝ) ^ 3 := by
      rw [hp0, hp1, dist_comm]; exact hleg1
    have hm' : (D'.tile i).pts m = D'.target.pts (k + 1) := by rw [hp1]; exact hm
    have hUW' : IsFlankPair (D'.tile i) m (D'.target.pts (k + 1)) U W := by rw [hp1]; exact hUW
    have hU' : D'.target.pts k - D'.target.pts (k + 1) = S • U := by rw [hp0, hp1]; exact hU
    exact leg_flank_c_side1 D' hco he hef hM' hAng k hb' ha' hL' hm' hUW' hS hU'
  · 
    have hb' : cornerAngle (D.target.pts (k + 2 + 1)) (D.target.pts (k + 2))
        (D.target.pts (k + 2 + 2)) = β := by rw [e1, e2]; exact hβ2
    have ha' : cornerAngle (D.target.pts (k + 2 + 1 + 1)) (D.target.pts (k + 2 + 1))
        (D.target.pts (k + 2 + 1 + 2)) = 3 * α := by rw [e3, e1]; exact hcorner
    have hL' : dist (D.target.pts (k + 2)) (D.target.pts (k + 2 + 1)) = (f : ℝ) ^ 3 := by
      rw [e1, dist_comm]; exact hleg2
    have hm' : (D.tile i).pts m = D.target.pts (k + 2 + 1) := by rw [e1]; exact hm
    have hUW' : IsFlankPair (D.tile i) m (D.target.pts (k + 2 + 1)) U W := by rw [e1]; exact hUW
    have hU' : D.target.pts (k + 2) - D.target.pts (k + 2 + 1) = S • U := by rw [e1]; exact hU
    exact leg_flank_c_side1 D hco he hef hM hAng (k + 2) hb' ha' hL' hm' hUW' hS hU'

structure R1Frame (D : CongruentDissection N) (e f : ℕ) (α β γ : ℝ) where
  A : Plane
  V : Plane
  P : Plane
  R : Plane
  uL : Plane
  uR : Plane
  h : Plane →ₗ[ℝ] ℝ
  hco : Nat.Coprime e f
  he : 1 ≤ e
  hef : e < f
  hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ
  hAng : MarchSlots.AngleData α β γ
  htarget : Set.range D.target.pts = {A, A + ((f : ℝ) ^ 3) • uL, R}
  hlegR : dist A R = (f : ℝ) ^ 3
  huL : ‖uL‖ = 1
  huR : ‖uR‖ = 1
  hV : V = A + ((f : ℝ) ^ 2) • uR
  hAP : dist A P = (f : ℝ) ^ 2 - (e : ℝ) ^ 2
  hVP : dist V P = (e : ℝ) * f
  hPJ1 : dist P (A + ((f : ℝ) ^ 2) • uL) = (e : ℝ) * f
  hh0 : h ≠ 0
  hhuR : h uR = 0
  hhP : h P < h A
  hhR : h A < h R
  hrbase : ∀ t : ℝ, 0 < t →
    A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + t) • uR ∉ D.target.carrier
  hrint : ∀ t : ℝ, 0 < t → t < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) →
    A + t • uR ∈ interior D.target.carrier
  hPint : P ∈ interior D.target.carrier
  hT1 : HalfTurnR3R4Glue.Present D
    {A, A + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • uR, A + (1 / (f : ℝ)) • (R - A)}
  hT2 : HalfTurnR3R4Glue.Present D {A, V, P}
  hT3 : HalfTurnR3R4Glue.Present D {A, P, A + ((f : ℝ) ^ 2) • uL}
  hPc : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ P - A = s • (((f : ℝ) ^ 3) • uL) + t • (R - A) ∧
    s + t = 1 / (f : ℝ)
  hVc : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • uR = s • (((f : ℝ) ^ 3) • uL) + t • (R - A) ∧
    s + t = 1 / (f : ℝ)
  hout : ∀ x y : ℝ, 1 < x + y →
    A + (x • (((f : ℝ) ^ 3) • uL) + y • (R - A)) ∉ D.target.carrier

set_option maxHeartbeats 1000000 in

theorem exists_r1frame (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3)
    (hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3)
    (hbase : dist (D.target.pts (k + 1)) (D.target.pts (k + 2))
      = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hlegc : LegFlanksC D k ((f : ℝ) ^ 2)) :
    Nonempty (R1Frame D e f α β γ) := by
  classical
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hlt : (e : ℝ) < f := by exact_mod_cast hef
  have he0 : (0 : ℝ) < e := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hf1 : (1 : ℝ) < f := by linarith
  set a : ℝ := (e : ℝ) * f with ha
  set b : ℝ := (f : ℝ) ^ 2 - (e : ℝ) ^ 2 with hb
  set c : ℝ := (f : ℝ) ^ 2 with hc
  have ha0 : a ≠ 0 := by rw [ha]; exact mul_ne_zero he0.ne' hf0.ne'
  have hb0 : 0 < b := by rw [hb]; nlinarith
  have hc0 : 0 < c := by positivity
  have hbc : b ≠ c := by rw [hb, hc]; intro h; nlinarith
  obtain ⟨L, R, G1, G3, hLR, cfg⟩ := apex_config D hM.hs0 hM.hs1 hM.hs2 ha0 hb0 hc0 hbc hAng
    hM.hα' hM.hβ' hM.hγ' k hcorner hlegc
  set A := D.target.pts k with hAdef
  have hC : ApexCone D.target A L R := cone_LR hLR
  have hLA : dist A L = (f : ℝ) ^ 3 := by
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hleg1
    · exact hleg2
  have hRA : dist A R = (f : ℝ) ^ 3 := by
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hleg2
    · exact hleg1
  have hLRd : dist L R = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbase
    · rw [dist_comm]; exact hbase
  have hLn : ‖L - A‖ = (f : ℝ) ^ 3 := by rw [← dist_eq_norm, dist_comm]; exact hLA
  have hRn : ‖R - A‖ = (f : ℝ) ^ 3 := by rw [← dist_eq_norm, dist_comm]; exact hRA
  have hcf : c / (f : ℝ) ^ 3 = 1 / (f : ℝ) := by rw [hc]; field_simp
  have hdistA : ∀ G : Plane, dist A (A + G) = ‖G‖ := fun G => by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  
  obtain ⟨s1, t1, hs1, ht1, hG1⟩ := cfg.hG1cone
  obtain ⟨s3, t3, hs3, ht3, hG3⟩ := cfg.hG3cone
  have hc1 : s1 * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) = f ∧ s1 + t1 = 1 / (f : ℝ) := by
    apply coeff_sum he0 hlt hs1 hLA hRA hLRd
    · rw [← hG1, hdistA, cfg.hG1]
    · rw [← hG1, ← hcf, ← hRn]; exact cfg.hT1a
  have hc3 : t3 * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) = f ∧ t3 + s3 = 1 / (f : ℝ) := by
    apply coeff_sum he0 hlt ht3 hRA hLA (by rw [dist_comm]; exact hLRd)
    · rw [add_comm (t3 • _), ← hG3, hdistA, cfg.hG3]
    · rw [add_comm (t3 • _), ← hG3, ← hcf, ← hLn, dist_comm]; exact cfg.hT3a
  have hsum1 := hc1.2
  have hsum3 := hc3.2
  have hvL : ((f : ℝ) ^ 3) • ((1 / (f : ℝ) ^ 3) • (L - A)) = L - A := by
    rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]
  
  have hside := cfg.hside
  have hcr : cross G1 (R - A) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hside; exact lt_irrefl _ hside
  set h : Plane →ₗ[ℝ] ℝ := (cross G1 (R - A)) • Erdos634.Geometry.crossL G1 with hhdef
  have happ : ∀ v, h v = cross G1 (R - A) * cross G1 v := fun v => by
    rw [hhdef, LinearMap.smul_apply, Erdos634.Geometry.crossL_apply, smul_eq_mul]
  have hG3neg : h G3 < 0 := by rw [happ, mul_comm]; exact hside
  have hRpos : 0 < h (R - A) := by
    rw [happ]; exact mul_self_pos.mpr hcr
  refine ⟨{
    A := A
    V := A + ((f : ℝ) ^ 2) • ((1 / b) • G1)
    P := A + G3
    R := R
    uL := (1 / (f : ℝ) ^ 3) • (L - A)
    uR := (1 / b) • G1
    h := h
    hco := hco
    he := he
    hef := hef
    hM := hM
    hAng := hAng
    htarget := ?_
    hlegR := hRA
    huL := ?_
    huR := ?_
    hV := rfl
    hAP := ?_
    hVP := ?_
    hPJ1 := ?_
    hh0 := ?_
    hhuR := ?_
    hhP := ?_
    hhR := ?_
    hrbase := ?_
    hrint := ?_
    hPint := ?_
    hT1 := ?_
    hT2 := ?_
    hT3 := ?_
    hPc := ?_
    hVc := ?_
    hout := ?_ }⟩
  · 
    have hL' : A + ((f : ℝ) ^ 3) • ((1 / (f : ℝ) ^ 3) • (L - A)) = L := by
      rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]; abel
    rw [hL', range_pts_eq D.target k]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.insert_comm _ _ _
    · ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [norm_smul, hLn, Real.norm_of_nonneg (by positivity), one_div_mul_cancel (by positivity)]
  · rw [norm_smul, cfg.hG1, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hb0.ne']
  · rw [hdistA, cfg.hG3]
  · rw [smul_smul, show (f : ℝ) ^ 2 * (1 / b) = c / b by rw [hc]; ring, dist_comm]
    exact cfg.hT2a
  · rw [smul_smul, show (f : ℝ) ^ 2 * (1 / (f : ℝ) ^ 3) = c / ‖L - A‖ by rw [hLn, hc]; ring,
      dist_comm]
    exact cfg.hT3a
  · intro h0
    have := congrArg (fun φ : Plane →ₗ[ℝ] ℝ => φ G3) h0
    simp only [LinearMap.zero_apply] at this
    rw [this] at hG3neg; exact lt_irrefl _ hG3neg
  · rw [happ, cross_smul_right, cross_self', mul_zero, mul_zero]
  · rw [map_add]; linarith
  · have : h R = h A + h (R - A) := by rw [← map_add]; congr 1; abel
    rw [this]; linarith
  · 
    intro τ hτ hmem
    have hpt : A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + τ) • ((1 / b) • G1)
        = A + ((((f : ℝ) * b + τ) / b * s1) • (L - A) + (((f : ℝ) * b + τ) / b * t1) • (R - A)) := by
      rw [hG1, smul_smul, smul_add, smul_smul, smul_smul, ← hb]; congr 2 <;> ring_nf
    rw [hpt] at hmem
    have hco' := ((mem_carrier_iff _ _).mp hmem) k
    rw [coord_LR hLR] at hco'
    have hbne := hb0.ne'
    have hfne := hf0.ne'
    have hx : ((f : ℝ) * b + τ) / b * s1 + ((f : ℝ) * b + τ) / b * t1 = 1 + τ / (b * f) := by
      rw [← mul_add, hsum1]; field_simp
    have : 0 < τ / (b * f) := div_pos hτ (mul_pos hb0 hf0)
    linarith
  · 
    intro τ hτ hτ2
    have hpt : A + τ • ((1 / b) • G1) = A + (τ / b) • (s1 • (L - A) + t1 • (R - A)) := by
      rw [hG1, smul_smul]; ring_nf
    rw [hpt]
    apply hC.inter s1 t1 (τ / b) hs1 ht1 (div_pos hτ hb0)
    rw [hsum1, div_mul_div_comm, mul_one, div_lt_one (mul_pos hb0 hf0)]
    rw [← hb] at hτ2
    have : (f : ℝ) * b = b * f := mul_comm _ _
    linarith
  · 
    rw [hG3, add_comm (s3 • _)]
    have hC' : ApexCone D.target A R L := hC.swap
    have := hC'.inter t3 s3 1 ht3 hs3 one_pos (by
      rw [one_mul, hsum3, div_lt_one hf0]; linarith)
    rwa [one_smul] at this
  · 
    obtain ⟨i, hi⟩ := cfg.hT1
    refine ⟨i, ?_⟩
    rw [hi, smul_smul, ← hb, mul_one_div_cancel hb0.ne', one_smul, hRn, hcf]
  · 
    obtain ⟨i, hi⟩ := cfg.hT2
    refine ⟨i, ?_⟩
    rw [hi, smul_smul, show (f : ℝ) ^ 2 * (1 / b) = c / b by rw [hc]; ring]
    exact congrArg (insert A) (Set.pair_comm _ _)
  · 
    obtain ⟨i, hi⟩ := cfg.hT3
    refine ⟨i, ?_⟩
    rw [hi, smul_smul, show (f : ℝ) ^ 2 * (1 / (f : ℝ) ^ 3) = c / ‖L - A‖ by rw [hLn, hc]; ring]
    exact congrArg (insert A) (Set.pair_comm _ _)
  · 
    refine ⟨s3, t3, hs3, ht3, ?_, by linarith⟩
    show A + G3 - A = s3 • (((f : ℝ) ^ 3) • ((1 / (f : ℝ) ^ 3) • (L - A))) + t3 • (R - A)
    rw [hvL, add_sub_cancel_left]; exact hG3
  · 
    refine ⟨s1, t1, hs1, ht1, ?_, hsum1⟩
    show ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • ((1 / b) • G1)
        = s1 • (((f : ℝ) ^ 3) • ((1 / (f : ℝ) ^ 3) • (L - A))) + t1 • (R - A)
    rw [hvL, smul_smul, ← hb, mul_one_div_cancel hb0.ne', one_smul]; exact hG1
  · 
    intro x y hxy hmem
    change A + (x • (((f : ℝ) ^ 3) • ((1 / (f : ℝ) ^ 3) • (L - A))) + y • (R - A))
      ∈ D.target.carrier at hmem
    rw [hvL] at hmem
    have hco' := ((mem_carrier_iff _ _).mp hmem) k
    rw [coord_LR hLR] at hco'
    linarith

theorem exists_r1frame_m1 (D : CongruentDissection N) {e f : ℕ} {α β γ : ℝ}
    (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f)
    (hM : HalfTurnR3R4Glue.ModelDataE D e f α β γ) (hAng : MarchSlots.AngleData α β γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (hβ1 : cornerAngle (D.target.pts (k + 2)) (D.target.pts (k + 1)) (D.target.pts k) = β)
    (hβ2 : cornerAngle (D.target.pts k) (D.target.pts (k + 2)) (D.target.pts (k + 1)) = β)
    (hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3)
    (hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3)
    (hbase : dist (D.target.pts (k + 1)) (D.target.pts (k + 2))
      = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) :
    Nonempty (R1Frame D e f α β γ) :=
  exists_r1frame D hco he hef hM hAng k hcorner hleg1 hleg2 hbase
    (legFlanksC_m1' D hco he hef hM hAng k hcorner hβ1 hβ2 hleg1 hleg2)

end Erdos634.Draft.R1Frame
end PackMod_43_03

section PackMod_43_04
namespace Erdos634.Geometry.CaseA.LemmaH

open Real

theorem key_rel {θ : ℝ} {r x y p : ℕ}
    (hX : 2 * ((r : ℝ) + x * Real.sin θ + y * Real.cos θ) ^ 2 = p) :
    let e := Complex.exp (θ * Complex.I)
    let A : ℂ := ((y : ℂ) - Complex.I * x) / 2
    let B : ℂ := ((y : ℂ) + Complex.I * x) / 2
    B ^ 2 + 2 * r * B * e + (r ^ 2 + 2 * A * B - p / 2) * e ^ 2 + 2 * r * A * e ^ 3
      + A ^ 2 * e ^ 4 = 0 := by
  intro e A B
  set e' := Complex.exp (-(θ : ℂ) * Complex.I) with he'_def
  have hee : e * e' = 1 := by
    show Complex.exp (θ * Complex.I) * e' = 1
    rw [he'_def, ← Complex.exp_add]; ring_nf; simp
  have hXc : 2 * ((r : ℂ) + x * Complex.sin θ + y * Complex.cos θ) ^ 2 = p := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hX
    push_cast at this
    exact this
  have hsin : Complex.sin θ = (e' - e) * Complex.I / 2 := rfl
  have hcos : Complex.cos θ = (e + e') / 2 := rfl
  rw [hsin, hcos] at hXc
  set Xc := (r : ℂ) + x * ((e' - e) * Complex.I / 2) + y * ((e + e') / 2) with hXc_def
  have hXe : Xc * e = r * e + A * e ^ 2 + B := by
    rw [hXc_def]
    simp only [A, B]
    linear_combination (↑x * Complex.I / 2 + ↑y / 2) * hee
  linear_combination (-(Xc * e + (r * e + A * e ^ 2 + B))) * hXe + (e ^ 2 / 2) * hXc

theorem indep4 {ζ ω : ℂ} (u : QI) (hu : u ≠ 0) (hωu : (u : ℂ) * ζ = ω) {M : ℕ}
    (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (h8 : 8 ≤ M.totient) :
    LinearIndependent QI (fun k : Fin 4 => ζ ^ (k : ℕ)) := by
  have hd := totient_le_two_mul_deg hω hM
  have h4 : 4 ≤ (minpoly QI ω).natDegree := by omega
  have hI := (linearIndependent_pow (K := QI) ω).comp (Fin.castLE h4) (Fin.castLE_injective h4)
  rw [Fintype.linearIndependent_iff] at hI ⊢
  intro g hg k
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have := hI (fun k => g k * u⁻¹ ^ (k : ℕ)) (by
    rw [← hg]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Function.comp_apply, Fin.val_castLE, IntermediateField.smul_def, smul_eq_mul]
    rw [← hωu]
    push_cast
    have e1 : (u : ℂ)⁻¹ ^ (k : ℕ) * ((u : ℂ) * ζ) ^ (k : ℕ) = ζ ^ (k : ℕ) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [mul_assoc, e1]) k
  simpa [hu] using this

theorem four_coeffs {θ : ℝ} {r x y p : ℕ}
    (hind : LinearIndependent QI (fun k : Fin 4 => Complex.exp (θ * Complex.I) ^ (k : ℕ)))
    (a0 a1 a2 a3 : QI)
    (hrel : Complex.exp (θ * Complex.I) ^ 4 = a0 + a1 * Complex.exp (θ * Complex.I)
      + a2 * Complex.exp (θ * Complex.I) ^ 2 + a3 * Complex.exp (θ * Complex.I) ^ 3)
    (hX : 2 * ((r : ℝ) + x * Real.sin θ + y * Real.cos θ) ^ 2 = p) :
    let A : ℂ := ((y : ℂ) - Complex.I * x) / 2
    let B : ℂ := ((y : ℂ) + Complex.I * x) / 2
    B ^ 2 + A ^ 2 * a0 = 0 ∧ 2 * r * B + A ^ 2 * a1 = 0 ∧
      (r ^ 2 + 2 * A * B - p / 2) + A ^ 2 * a2 = 0 ∧ 2 * r * A + A ^ 2 * a3 = 0 := by
  intro A B
  have hk := key_rel (r := r) (x := x) (y := y) (p := p) hX
  simp only at hk
  set e := Complex.exp (θ * Complex.I)
  set iQ : QI := ⟨Complex.I, I_mem⟩
  have hc2 : ((2 : QI) : ℂ) = 2 := by
    rw [show (2 : QI) = ((2 : ℕ) : QI) from (Nat.cast_ofNat).symm]; push_cast; rfl
  set A' : QI := ((y : QI) - iQ * (x : QI)) / 2
  set B' : QI := ((y : QI) + iQ * (x : QI)) / 2
  have hA : (A' : ℂ) = A := by simp [A', iQ, hc2, A]
  have hB : (B' : ℂ) = B := by simp [B', iQ, hc2, B]
  set g : Fin 4 → QI := ![B' ^ 2 + A' ^ 2 * a0, 2 * (r : QI) * B' + A' ^ 2 * a1,
    ((r : QI) ^ 2 + 2 * A' * B' - (p : QI) / 2) + A' ^ 2 * a2, 2 * (r : QI) * A' + A' ^ 2 * a3]
  have hsum : ∑ k, g k • (fun k : Fin 4 => e ^ (k : ℕ)) k = 0 := by
    rw [Fin.sum_univ_four]
    simp only [IntermediateField.smul_def, smul_eq_mul]
    have g0 : g 0 = B' ^ 2 + A' ^ 2 * a0 := rfl
    have g1 : g 1 = 2 * (r : QI) * B' + A' ^ 2 * a1 := rfl
    have g2 : g 2 = ((r : QI) ^ 2 + 2 * A' * B' - (p : QI) / 2) + A' ^ 2 * a2 := rfl
    have g3 : g 3 = 2 * (r : QI) * A' + A' ^ 2 * a3 := rfl
    have c0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have c1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have c2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have c3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [g0, g1, g2, g3, c0, c1, c2, c3]
    push_cast
    simp only [hc2, hA, hB]
    linear_combination hk - A ^ 2 * hrel
  have hz := Fintype.linearIndependent_iff.mp hind g hsum
  have z0 := congrArg Subtype.val (hz 0)
  have z1 := congrArg Subtype.val (hz 1)
  have z2 := congrArg Subtype.val (hz 2)
  have z3 := congrArg Subtype.val (hz 3)
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons] at z0 z1 z2 z3
  push_cast at z0 z1 z2 z3
  simp only [hc2, hA, hB] at z0 z1 z2 z3
  exact ⟨by simpa [hc2, hA, hB] using z0, by simpa [hc2, hA, hB] using z1, by simpa [hc2, hA, hB] using z2, by simpa [hc2, hA, hB] using z3⟩

theorem sq_eq_two_sq {a b : ℤ} (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  by_contra hb
  apply irrational_sqrt_two
  refine ⟨|(a : ℚ)| / |(b : ℚ)|, ?_⟩
  have hb' : (|(b : ℝ)|) ≠ 0 := by simpa using hb
  have hsq : (|(a : ℝ)| / |(b : ℝ)|) ^ 2 = 2 := by
    rw [div_pow, sq_abs, sq_abs]
    have : ((a : ℝ)) ^ 2 = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h
    rw [this]; field_simp
  have := Real.sqrt_sq (show (0 : ℝ) ≤ |(a : ℝ)| / |(b : ℝ)| by positivity)
  rw [hsq] at this
  push_cast
  exact this.symm

theorem three_sq_ne_prime {x p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : 3 * x ^ 2 ≠ p := by
  intro h
  rcases hp.eq_one_or_self_of_dvd 3 ⟨x ^ 2, h.symm⟩ with h1 | h1 <;> omega

theorem exp_pi_div_two_I : Complex.exp (↑(Real.pi / 2) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I]; push_cast; rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

theorem exp_pow_eq {θ : ℝ} (k : ℕ) :
    Complex.exp (θ * Complex.I) ^ k = Complex.exp (↑(k * θ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]; push_cast; ring_nf

theorem prim_of {θ : ℝ} {j M : ℕ} (hM : M ≠ 0) (hj : j.Coprime M)
    (hθ : θ = 2 * Real.pi * j / M) : IsPrimitiveRoot (Complex.exp (θ * Complex.I)) M := by
  have h := Complex.isPrimitiveRoot_exp_of_coprime j M hM hj
  convert h using 2
  rw [hθ]; push_cast; ring

theorem core_pi_div_eight : HCore (Real.pi / 8) := by
  intro r x y p hp hp5 hX
  have hprim := prim_of (θ := Real.pi / 8) (j := 1) (M := 16) (by norm_num) (by norm_num)
    (by push_cast; ring)
  have hind := indep4 (ζ := Complex.exp (↑(Real.pi / 8) * Complex.I)) (1 : QI) one_ne_zero
    (by simp) hprim (by norm_num) (by decide)
  have hrel : Complex.exp (↑(Real.pi / 8) * Complex.I) ^ 4 =
      ((⟨Complex.I, I_mem⟩ : QI) : ℂ) + ((0 : QI) : ℂ) * Complex.exp (↑(Real.pi / 8) * Complex.I)
      + ((0 : QI) : ℂ) * Complex.exp (↑(Real.pi / 8) * Complex.I) ^ 2
      + ((0 : QI) : ℂ) * Complex.exp (↑(Real.pi / 8) * Complex.I) ^ 3 := by
    rw [exp_pow_eq, show ((4 : ℕ) : ℝ) * (Real.pi / 8) = Real.pi / 2 by push_cast; ring,
      exp_pi_div_two_I]
    simp
  obtain ⟨e0, e1, e2, -⟩ := four_coeffs hind _ _ _ _ hrel hX
  simp only [IntermediateField.coe_zero, mul_zero, add_zero] at e0 e1 e2
  have r0 := congrArg Complex.re e0; have i0 := congrArg Complex.im e0
  have r1 := congrArg Complex.re e1; have i1 := congrArg Complex.im e1
  have r2 := congrArg Complex.re e2
  simp [sq] at r0 i0 r1 i1 r2
  
  rcases i1 with hr | hx
  · subst hr
    have hq : ((x : ℤ) - y) ^ 2 = 2 * (y : ℤ) ^ 2 := by
      have : ((x : ℝ) - y) ^ 2 = 2 * (y : ℝ) ^ 2 := by linear_combination (-4) * r0
      exact_mod_cast this
    have hy : (y : ℤ) = 0 := sq_eq_two_sq hq
    have hy' : y = 0 := by exact_mod_cast hy
    subst hy'
    have hx : (x : ℤ) = 0 := by simpa using hq
    have hx' : x = 0 := by exact_mod_cast hx
    subst hx'
    have : (p : ℝ) = 0 := by simp at r2; linarith
    have : p = 0 := by exact_mod_cast this
    exact hp.ne_zero this
  · subst hx
    rcases r1 with hr | hy
    · subst hr
      have : (y : ℝ) = 0 := by simp at r0; nlinarith
      have hy' : y = 0 := by exact_mod_cast this
      subst hy'
      have : (p : ℝ) = 0 := by simp at r2; linarith
      have : p = 0 := by exact_mod_cast this
      exact hp.ne_zero this
    · subst hy
      have : 2 * (r : ℝ) ^ 2 = p := by simp at r2; linarith
      exact two_sq_ne_prime hp (by omega) (by exact_mod_cast this)

theorem exp_eq_cos_sin (t : ℝ) :
    Complex.exp (↑t * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem core_pi_div_twelve : HCore (Real.pi / 12) := by
  intro r x y p hp hp5 hX
  have hprim := prim_of (θ := Real.pi / 12) (j := 1) (M := 24) (by norm_num) (by norm_num)
    (by push_cast; ring)
  have hind := indep4 (ζ := Complex.exp (↑(Real.pi / 12) * Complex.I)) (1 : QI) one_ne_zero
    (by simp) hprim (by norm_num) (by decide)
  have hrel : Complex.exp (↑(Real.pi / 12) * Complex.I) ^ 4 =
      ((1 : QI) : ℂ) + ((0 : QI) : ℂ) * Complex.exp (↑(Real.pi / 12) * Complex.I)
      + ((⟨Complex.I, I_mem⟩ : QI) : ℂ) * Complex.exp (↑(Real.pi / 12) * Complex.I) ^ 2
      + ((0 : QI) : ℂ) * Complex.exp (↑(Real.pi / 12) * Complex.I) ^ 3 := by
    have h4 : Complex.exp (↑(Real.pi / 12) * Complex.I) ^ 4
        = Complex.exp (↑(Real.pi / 3) * Complex.I) := by
      rw [exp_pow_eq]; congr 2; push_cast; ring
    have h2 : Complex.exp (↑(Real.pi / 12) * Complex.I) ^ 2
        = Complex.exp (↑(Real.pi / 6) * Complex.I) := by
      rw [exp_pow_eq]; congr 2; push_cast; ring
    rw [h4, h2, exp_eq_cos_sin (Real.pi / 3), exp_eq_cos_sin (Real.pi / 6),
      Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
    simp only [IntermediateField.coe_one, IntermediateField.coe_zero, zero_mul, add_zero]
    show _ = 1 + Complex.I * _
    push_cast
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  obtain ⟨e0, e1, e2, -⟩ := four_coeffs hind _ _ _ _ hrel hX
  simp only [IntermediateField.coe_zero, IntermediateField.coe_one, mul_zero, add_zero,
    mul_one] at e0 e1 e2
  have r0 := congrArg Complex.re e0
  have r1 := congrArg Complex.im e1
  have r2 := congrArg Complex.re e2
  simp [sq] at r0 r1 r2
  rcases r1 with hr | hx
  · subst hr
    have hxy : (x : ℝ) = y := by
      have h0 : ((x : ℝ) - y) * (x + y) = 0 := by linear_combination (-2) * r0
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
        have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
        linarith
    have : 3 * (x : ℝ) ^ 2 = p := by rw [← hxy] at r2; simp at r2; linarith
    exact three_sq_ne_prime hp hp5 (by exact_mod_cast this)
  · subst hx
    have hy' : y = 0 := by
      first
      | exact r0
      | exact_mod_cast (show (y : ℝ) = 0 by nlinarith)
    subst hy'
    have : 2 * (r : ℝ) ^ 2 = p := by simp at r2; linarith
    exact two_sq_ne_prime hp (by omega) (by exact_mod_cast this)

theorem core_pi_div_ten : HCore (Real.pi / 10) := by
  intro r x y p hp hp5 hX
  have hprim := prim_of (θ := Real.pi / 10) (j := 1) (M := 20) (by norm_num) (by norm_num)
    (by push_cast; ring)
  have hind := indep4 (ζ := Complex.exp (↑(Real.pi / 10) * Complex.I)) (1 : QI) one_ne_zero
    (by simp) hprim (by norm_num) (by decide)
  have h5 : Complex.exp (↑(Real.pi / 10) * Complex.I) ^ 5 = Complex.I := by
    rw [exp_pow_eq, show ((5 : ℕ) : ℝ) * (Real.pi / 10) = Real.pi / 2 by push_cast; ring,
      exp_pi_div_two_I]
  have hμ : IsPrimitiveRoot (Complex.exp (↑(Real.pi / 10) * Complex.I) ^ 4) 5 := by
    rw [exp_pow_eq]
    exact prim_of (j := 1) (by norm_num) (by norm_num) (by push_cast; ring)
  have hΦ := hμ.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hΦ
  generalize hz : Complex.exp (↑(Real.pi / 10) * Complex.I) = ζ at h5 hΦ
  have hrel : ζ ^ 4 = Subtype.val (-1 : QI) + Subtype.val (⟨Complex.I, I_mem⟩ : QI) * ζ
      + Subtype.val (1 : QI) * ζ ^ 2 + Subtype.val (-(⟨Complex.I, I_mem⟩ : QI)) * ζ ^ 3 := by
    push_cast
    linear_combination hΦ - (ζ * ((ζ ^ 5) ^ 2 + Complex.I * ζ ^ 5 - 1) + ζ ^ 2 * (ζ ^ 5 + Complex.I)
      + ζ ^ 3) * h5 - (ζ ^ 2 + ζ ^ 6) * Complex.I_sq
  subst hz
  obtain ⟨e0, e1, e2, -⟩ := four_coeffs hind (-1) _ 1 _ hrel hX
  push_cast at e0 e1 e2
  have i0 := congrArg Complex.im e0
  have r1 := congrArg Complex.re e1
  have i1 := congrArg Complex.im e1
  have r2 := congrArg Complex.re e2
  simp [sq] at i0 r1 i1 r2
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hxy : (x : ℝ) * y = 0 := by nlinarith only [i0]
  rcases mul_eq_zero.mp hxy with hx | hy
  · have hy : (y : ℝ) = 0 := by rw [hx] at i1; nlinarith only [i1, hy0, hr0, mul_nonneg hy0 hr0]
    have : 2 * (r : ℝ) ^ 2 = p := by rw [hx, hy] at r2; linarith
    exact two_sq_ne_prime hp (by omega) (by exact_mod_cast this)
  · rw [hy] at i1 r2
    have hx4 : (x : ℝ) * (4 * r - x) = 0 := by linear_combination 4 * i1
    rcases mul_eq_zero.mp hx4 with hx | hx
    · have : 2 * (r : ℝ) ^ 2 = p := by rw [hx] at r2; linarith
      exact two_sq_ne_prime hp (by omega) (by exact_mod_cast this)
    · have hx' : (x : ℝ) = 4 * r := by linarith
      have : 2 * ((5 * r ^ 2 : ℕ) : ℝ) = p := by push_cast; rw [hx'] at r2; linarith
      have h2 : 2 * (5 * r ^ 2) = p := by exact_mod_cast this
      rcases hp.eq_one_or_self_of_dvd 2 ⟨_, h2.symm⟩ with h1 | h1 <;> omega

theorem core_pi_div_five : HCore (Real.pi / 5) := by
  intro r x y p hp hp5 hX
  set ζ := Complex.exp (↑(Real.pi / 5) * Complex.I) with hζ
  have hprim := prim_of (θ := 7 * Real.pi / 10) (j := 7) (M := 20) (by norm_num) (by norm_num)
    (by push_cast; ring)
  have hu : ((⟨Complex.I, I_mem⟩ : QI) : ℂ) * ζ = Complex.exp (↑(7 * Real.pi / 10) * Complex.I) := by
    have e7 : Complex.exp (↑(7 * Real.pi / 10) * Complex.I)
        = Complex.exp (↑(Real.pi / 2) * Complex.I) * Complex.exp (↑(Real.pi / 5) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    show Complex.I * ζ = _
    rw [e7, exp_pi_div_two_I, hζ]
  have hind := indep4 (ζ := ζ) _ iQ_ne hu hprim (by norm_num) (by decide)
  have h5 : ζ ^ 5 = -1 := by
    rw [hζ, exp_pow_eq, show ((5 : ℕ) : ℝ) * (Real.pi / 5) = Real.pi by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hne : ζ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hζ, exp_eq_cos_sin] at this
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.one_re, Complex.zero_re, mul_zero, zero_mul, sub_zero] at this
    have hc : 0 < Real.cos (Real.pi / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩
    linarith
  have hq : ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := by
    have : (ζ + 1) * (ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1) = 0 := by linear_combination h5
    exact (mul_eq_zero.mp this).resolve_left hne
  have hrel : ζ ^ 4 = ((-1 : QI) : ℂ) + ((1 : QI) : ℂ) * ζ + ((-1 : QI) : ℂ) * ζ ^ 2
      + ((1 : QI) : ℂ) * ζ ^ 3 := by
    push_cast
    linear_combination hq
  obtain ⟨e0, e1, e2, e3⟩ := four_coeffs hind _ _ _ _ hrel hX
  push_cast at e0 e1 e2 e3
  have i0 := congrArg Complex.im e0
  have r1 := congrArg Complex.re e1
  have r2 := congrArg Complex.re e2
  simp [sq] at i0 r1 r2
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hxy : (x : ℝ) * y = 0 := by nlinarith only [i0]
  have hx : (x : ℝ) = 0 ∧ (y : ℝ) = 0 := by
    rcases mul_eq_zero.mp hxy with hx | hy
    · rw [hx] at r1; exact ⟨hx, by nlinarith only [r1, hy0, hr0, mul_nonneg hy0 hr0]⟩
    · rw [hy] at r1; exact ⟨by nlinarith only [r1, hx0, hr0, mul_nonneg hx0 hr0], hy⟩
  have : 2 * (r : ℝ) ^ 2 = p := by rw [hx.1, hx.2] at r2; linarith
  exact two_sq_ne_prime hp (by omega) (by exact_mod_cast this)

theorem lemmaH {N : ℕ} (D : CongruentDissection N) {θ : ℝ} (hq : ∃ q : ℚ, θ = q * Real.pi)
    (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = θ) (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = θ) (hj : D.target.angleAt j = θ) :
    ¬ (N.Prime ∧ 5 ≤ N) :=
  lemmaH_rational ⟨core_pi_div_eight, core_pi_div_twelve, core_pi_div_ten, core_pi_div_five⟩
    D hq hθ0 hθ2 hpq hmp hmq hij hi hj

theorem hcore_all {θ : ℝ} (hq : ∃ q : ℚ, θ = q * Real.pi) (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    HCore θ :=
  hcore_rational ⟨core_pi_div_eight, core_pi_div_twelve, core_pi_div_ten, core_pi_div_five⟩
    hq hθ0 hθ2

end Erdos634.Geometry.CaseA.LemmaH
end PackMod_43_04

section PackMod_43_05
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

set_option maxHeartbeats 1000000 in

theorem Row14.setup (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β)
    (hP2 : D.target.angleAt 2 = α + β) :
    ∃ (s : ℝ) (S : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧
      D.target.oppLen 1 = (1 - s ^ 2) * D.target.oppLen 2 ∧
      (S : ℝ) * c = s * D.target.oppLen 2 ∧
      (N : ℝ) * s ^ 2 = (S : ℝ) ^ 2 * (2 - s ^ 2) := by
  
  set anc := (D.target.leftUnit 0).angle with hancdef
  have e2α : ((2 * α : ℝ) : Real.Angle)
      = ((((-2 : ℤ) : ℝ) * Real.pi + ((4 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have eβ : ((β : ℝ) : Real.Angle)
      = ((((2 : ℤ) : ℝ) * Real.pi + ((-3 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have eAB : ((α + β : ℝ) : Real.Angle)
      = ((((1 : ℤ) : ℝ) * Real.pi + ((-1 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα 1 anc).L := by
    intro k
    fin_cases k
    · show ((D.target.angleAt 0 : ℝ) : Real.Angle) ∈ _
      rw [hP0, e2α]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 1 : ℝ) : Real.Angle) ∈ _
      rw [hP1, eβ]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 2 : ℝ) : Real.Angle) ∈ _
      rw [hP2, eAB]; exact chiAt_mem _ _ _ _ _ _
  have hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα 1 anc).L :=
    D.model.threeAlpha_angles_mem hα hrel h 1
  have hc2α : (chiAt α hα 1 anc).chi ((2 * α : ℝ) : Real.Angle) = 1 := by
    rw [e2α, chiAt_chi, if_pos (by decide)]
  have hcβ : (chiAt α hα 1 anc).chi ((β : ℝ) : Real.Angle) = -1 := by
    rw [eβ, chiAt_chi, if_neg (by decide)]
  have hcAB : (chiAt α hα 1 anc).chi ((α + β : ℝ) : Real.Angle) = 1 := by
    rw [eAB, chiAt_chi, if_pos (by decide)]
  have hPK : (chiAt α hα 1 anc).paperK D.target
      = -(D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2) := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, hc2α, hcβ, hcAB]
    ring
  have hMm : (chiAt α hα 1 anc).paperK D.model = a + b + c := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ hmodel, chiAt_tileValue]
    exact threeAlpha_tileValue_minus D.model hα hrel h
  obtain ⟨S, -, -, hSe⟩ := D.triangle_boundary_anchor (chiAt α hα 1 anc)
    (chiAt_sq _ _ _ _) hmodel htarget 0 rfl
  have hchi2 : (chiAt α hα 1 anc).chi ((D.target.angleAt (0 + 2) : ℝ) : Real.Angle) = 1 := by
    rw [show (0 : Fin 3) + 2 = 2 from rfl, hP2, hcAB]
  rw [hMm, hchi2, hPK] at hSe
  
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, -⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hu0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hAB : Real.sin (α + β) = Real.cos (α / 2) := by
    rw [show α + β = Real.pi / 2 - α / 2 by linarith, Real.sin_pi_div_two_sub]
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have e := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at e
    have p := Real.sin_sq_add_cos_sq (α / 2)
    linear_combination e + 2 * p
  have h2α : Real.sin (2 * α) = 2 * Real.sin (α / 2) * Real.cos (α / 2) * (2 - 4 * Real.sin (α / 2) ^ 2) := by
    rw [Real.sin_two_mul, tα, hcos]; ring
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, h2α, hAB] at lt0
  rw [hP1, hP2, tβ, hAB] at lt1
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hZ : 0 < D.target.oppLen 2 := D.target.oppLen_pos 2
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set Y := D.target.oppLen 1 with hYdef
  set Z := D.target.oppLen 2 with hZdef
  have ha : a = 2 * u * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  have hXZ : X = 2 * u * (2 - 4 * u ^ 2) * Z :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * lt0)
  have hYZ : Y = (1 - 4 * u ^ 2) * Z :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * lt1)
  set s := 2 * u with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hfac : 0 < 2 + s - s ^ 2 := by have : s * s < 1 * 1 := mul_lt_mul hs1 hs1.le hs0 zero_le_one; nlinarith only [this, hs0]
  have hSZ : (S : ℝ) * c = s * Z := by
    have e : (2 + s - s ^ 2) * ((S : ℝ) * c - s * Z) = 0 := by
      rw [ha, hb, hXZ, hYZ] at hSe
      linear_combination hSe
    have := (mul_eq_zero.mp e).resolve_left hfac.ne'
    linarith
  
  have hA := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA, mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← hXdef, ← hYdef, ← hZdef, hXZ, hYZ] at hT
  rw [ha, hb] at hMo
  have hG : 0 < s ^ 2 * (2 - s) * (1 - s) ^ 2 * (1 + s) ^ 2 * (2 + s) := by
    have e1 : 0 < (1 - s) ^ 2 := pow_pos (by linarith) 2
    have e2 : 0 < (1 + s) ^ 2 := pow_pos (by linarith) 2
    have e3 : 0 < s ^ 2 := pow_pos hs0 2
    have h1 : 0 < 2 - s := by linarith
    have h2 : 0 < 2 + s := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos e3 h1) e1) e2) h2
  have key : (s ^ 2 * (2 - s) * (1 - s) ^ 2 * (1 + s) ^ 2 * (2 + s)) *
      ((Z ^ 2 * (2 - s ^ 2) - N * c ^ 2) * (Z ^ 2 * (2 - s ^ 2) + N * c ^ 2)) = 0 := by
    rw [hsdef] at hT hMo ⊢
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hsum : 0 < Z ^ 2 * (2 - s ^ 2) + N * c ^ 2 := add_pos_of_pos_of_nonneg (mul_pos (pow_pos hZ 2) (by have := mul_lt_mul hs1 hs1.le hs0 zero_le_one; linarith [sq s]))
      (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg c))
  have hArea : Z ^ 2 * (2 - s ^ 2) = N * c ^ 2 := by
    rcases mul_eq_zero.mp key with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hsum.ne'
  have hfin : c ^ 2 * ((N : ℝ) * s ^ 2 - (S : ℝ) ^ 2 * (2 - s ^ 2)) = 0 := by
    linear_combination (-(s ^ 2)) * hArea - (2 - s ^ 2) * (s * Z + (S : ℝ) * c) * hSZ
  refine ⟨s, S, hs0, hs1, hc, ?_, ?_, ?_, hSZ, ?_⟩
  · rw [ha]
  · rw [hb]; ring
  · rw [hYZ]; ring
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left (pow_pos hc 2).ne')

theorem Row14.rational_real (D : CongruentDissection N) (α β : ℝ)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (hm0 : D.model.angleAt 0 = α) (hm1 : D.model.angleAt 1 = β)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) :
    ∃ r : ℚ, D.model.oppLen 0 = (r : ℝ) * D.model.oppLen 2 := by
  have hm2 : D.model.angleAt 2 = 2 * α + β := by
    have := D.model.angleAt_sum; rw [hm0, hm1] at this; linarith
  have hP2 : D.target.angleAt 2 = α + β := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  have h3 : D.model.ThreeAlphaData α β (D.model.oppLen 0) (D.model.oppLen 1) (D.model.oppLen 2) :=
    ⟨1, hm0, rfl, hm1, rfl, hm2, rfl⟩
  obtain ⟨s, S, hs0, hs1, hc, ha, hb, hYZ, hSZ, hArea⟩ := Row14.setup D hirr hrel h3 hP0 hP1 hP2
  have hN : 0 < N := D.toDissection.pos
  
  have hαpos : 0 < α := hm0 ▸ D.model.angleAt_pos' 0
  have hβpos : 0 < β := hm1 ▸ D.model.angleAt_pos' 1
  have hπ := Real.pi_pos
  set γ := 2 * α + β with hγdef
  have hαβ : α ≠ β := by
    intro e; apply hirr; exact ⟨1 / 5, by push_cast; linarith⟩
  have hαγ : α ≠ γ := by intro e; linarith
  have hβγ : β ≠ γ := by intro e; linarith
  have hαπ : α ≠ Real.pi := by intro e; linarith
  have hβπ : β ≠ Real.pi := by intro e; linarith
  have hγπ : γ ≠ Real.pi := by intro e; linarith
  
  have hscal : ∀ m m' : Fin 3, m ≠ m' →
      TilePlacement.sideOpp D.model m ≠ TilePlacement.sideOpp D.model m' := by
    have hs2 : s ^ 2 < 1 := by nlinarith only [mul_lt_mul hs1 hs1.le hs0 zero_le_one]
    have hab : D.model.oppLen 0 ≠ D.model.oppLen 1 := by
      intro e
      rw [ha, hb] at e
      have e' : s = 1 - s ^ 2 := mul_right_cancel₀ hc.ne' e
      
      have hsin : s = 2 * Real.sin (α / 2) := by
        obtain ⟨tγ, tα, -, -⟩ := threeAlpha_sin_table hrel
        have ls := D.model.lawSin 0 2
        rw [hm0, hm2, tα, tγ, ha] at ls
        have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have : (s - 2 * Real.sin (α / 2)) * (Real.cos (α / 2) * D.model.oppLen 2) = 0 := by
          linear_combination (-1 : ℝ) * ls
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_pos hco hc).ne')
      have hq : 4 * Real.sin (α / 2) ^ 2 + 2 * Real.sin (α / 2) - 1 = 0 := by
        rw [hsin] at e'; linear_combination e'
      have := golden_alpha hαpos (by linarith) hq
      exact hirr ⟨1 / 5, by push_cast; linarith⟩
    have hac : D.model.oppLen 0 ≠ D.model.oppLen 2 := by
      intro e; rw [ha] at e
      have : (s - 1) * D.model.oppLen 2 = 0 := by linear_combination e
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hbc : D.model.oppLen 1 ≠ D.model.oppLen 2 := by
      intro e; rw [hb] at e
      have : s ^ 2 * D.model.oppLen 2 = 0 := by linear_combination -e
      rcases mul_eq_zero.mp this with h | h
      · exact (pow_ne_zero 2 hs0.ne') h
      · linarith
    intro m m' hmm'
    show D.model.oppLen m ≠ D.model.oppLen m'
    fin_cases m <;> fin_cases m' <;> simp at hmm' ⊢
    · exact hab
    · exact hac
    · exact fun e => hab e.symm
    · exact hbc
    · exact fun e => hac e.symm
    · exact fun e => hbc e.symm
  
  obtain ⟨Pc, Qc, Rc, hRc, hw⟩ := Erdos634.Row14F4.row14_side_word hN D α β γ hαβ hαγ hαπ
    hαpos.ne' hβγ hβπ hβpos.ne' hγπ (by linarith) hπ.ne' rfl hrel hirr hscal hm0 hm1 hm2 2
    (dirFun D.target 2).linear (hker_wallFun D.target 2)
    (Erdos634.Draft.ApexLegWord.hdirab_dirFun D.target 2)
    (hthird_general D.toDissection _ 0
      (wallFun_linear_ne_zero D.target 2)
      (fun y hy => Erdos634.SideWall.wallFun_le D.target 2 hy))
    (Or.inr hP2) (Or.inl hP0) (hiso_wallFun' D.target 2)
  have hw' : D.target.oppLen 1 = Pc * (s * D.model.oppLen 2) + Qc * ((1 - s ^ 2) * D.model.oppLen 2)
      + Rc * D.model.oppLen 2 := by
    rw [← ha, ← hb]; exact hw
  
  have hS : (S : ℝ) ≠ 0 := by
    intro e; rw [e, zero_mul] at hSZ
    have := mul_pos hs0 (D.target.oppLen_pos 2); linarith
  have hS' : S ≠ 0 := by exact_mod_cast hS
  have hden : (0 : ℚ) < N + S ^ 2 := by positivity
  set T : ℚ := 2 * S ^ 2 / (N + S ^ 2) with hTdef
  have ht : s ^ 2 = (T : ℝ) := by
    rw [hTdef]; push_cast
    have hd : (0 : ℝ) < N + (S : ℝ) ^ 2 := by exact_mod_cast hden
    rw [eq_div_iff hd.ne']; linear_combination hArea
  have hT0 : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hS'))) hden.ne'
  have ht1 : (0 : ℝ) < 1 - s ^ 2 := by nlinarith only [mul_lt_mul hs1 hs1.le hs0 zero_le_one]
  have key : (Pc : ℝ) * s + Qc * (1 - s ^ 2) + Rc = S * (1 - s ^ 2) / s := by
    rw [eq_div_iff hs0.ne']
    refine mul_left_cancel₀ hc.ne' ?_
    linear_combination (-s) * hw' + s * hYZ - (1 - s ^ 2) * hSZ
  have hword : ((Pc : ℤ) : ℝ) * s + (Qc : ℝ) * (1 - s ^ 2) + (Rc : ℝ)
      = ((S : ℤ) : ℝ) * (1 - s ^ 2) / s ^ 2 * s := by
    push_cast; rw [key]; field_simp
  have hrat := Erdos634.Row14.row14_rational s (s ^ 2) T ht hT0 ht1 (Pc : ℤ) S Qc Rc hword hRc
  unfold Erdos634.Row14.NotRat at hrat
  push_neg at hrat
  obtain ⟨q, hq⟩ := hrat
  exact ⟨q, by rw [ha, hq]⟩

theorem Row14.rational_real_angle_witness (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 3) :
    let β := (Real.pi - 3 * α) / 2
    0 < β ∧ 3 * α + 2 * β = Real.pi ∧ α + β + (2 * α + β) = Real.pi ∧
      0 < 2 * α ∧ 0 < α + β ∧ 2 * α + β + (α + β) = Real.pi := by
  intro β
  refine ⟨by simp only [β]; linarith, by simp only [β]; ring, by simp only [β]; ring,
    by linarith, by simp only [β]; linarith, by simp only [β]; ring⟩

end Erdos634.Geometry
end PackMod_43_05

section PackMod_43_06
namespace Erdos634.Draft.ApexFrameReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4Glue

variable {N : ℕ}

structure M1Data (D : CongruentDissection N) (e f : ℕ) (α β γ : ℝ) (k : Fin 3) : Prop where
  hco : Nat.Coprime e f
  he : 2 ≤ e
  hef : e + 2 ≤ f
  hM : ModelDataE D e f α β γ
  hAng : MarchSlots.AngleData α β γ
  hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 3 * α
  hβ1 : cornerAngle (D.target.pts (k + 2)) (D.target.pts (k + 1)) (D.target.pts k) = β
  hβ2 : cornerAngle (D.target.pts k) (D.target.pts (k + 2)) (D.target.pts (k + 1)) = β
  hleg1 : dist (D.target.pts k) (D.target.pts (k + 1)) = (f : ℝ) ^ 3
  hleg2 : dist (D.target.pts k) (D.target.pts (k + 2)) = (f : ℝ) ^ 3
  hbase : dist (D.target.pts (k + 1)) (D.target.pts (k + 2))
    = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)

theorem frame {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : M1Data D e f α β γ k) : Nonempty (HFrame D e f α β γ) :=
  ApexLegWord.exists_hframe_m1 D h.hco h.he h.hef h.hM h.hAng k h.hcorner h.hβ1 h.hβ2 h.hleg1
    h.hleg2 h.hbase

theorem two_gamma_at_pprime {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
    (F : HFrame D e f α β γ) :
    ∃ i2 i3 : Fin N, i2 ≠ i3 ∧ Set.range (D.tile i2).pts = {F.A, F.V, F.P} ∧
      Set.range (D.tile i3).pts = {F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} ∧
      (D.tile i2).localAngle F.P = γ ∧ (D.tile i3).localAngle F.P = γ := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have hloc := fun {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) =>
    localAngle_of_rangeE D hab hac hbc F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr
  have hf2 : (0 : ℝ) ≤ (f : ℝ) ^ 2 := by positivity
  have hAV : dist F.A F.V = (f : ℝ) ^ 2 := by rw [F.hV]; exact dist_self_add_unit F.huR hf2
  have hAJ : dist F.A (F.A + ((f : ℝ) ^ 2) • F.uL) = (f : ℝ) ^ 2 := dist_self_add_unit F.huL hf2
  obtain ⟨i2, h2⟩ := F.hT2
  obtain ⟨i3, h3⟩ := F.hT3
  have h2' : Set.range (D.tile i2).pts = {F.P, F.A, F.V} := by
    rw [h2]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h3' : Set.range (D.tile i3).pts = {F.P, F.A, F.A + ((f : ℝ) ^ 2) • F.uL} := by
    rw [h3]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨i2, i3, ?_, h2, h3, (hloc h2').2.2 hAV, (hloc h3').2.2 hAJ⟩
  intro heq
  subst heq
  have hVmem : F.V ∈ ({F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} : Set Plane) := by
    rw [← h3, h2]; simp
  have hef := F.hef
  have he := F.he
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have hfpos : (0 : ℝ) < f := by linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hVmem
  rcases hVmem with hVA | hVP | hVJ
  · rw [hVA, dist_self] at hAV; nlinarith
  · have := F.hVP; rw [hVP, dist_self] at this; nlinarith
  · have huRL : F.uR = F.uL := by
      have h' : ((f : ℝ) ^ 2) • F.uR = ((f : ℝ) ^ 2) • F.uL := by
        have := hVJ; rw [F.hV] at this; exact add_left_cancel this
      exact smul_right_injective _ (by positivity : ((f : ℝ) ^ 2) ≠ 0) h'
    have hJ3 : F.A + ((f : ℝ) ^ 3) • F.uL ∈ D.target.carrier := by
      apply subset_convexHull ℝ _
      rw [F.htarget]; simp
    apply F.hrbase ((f : ℝ) * (e : ℝ) ^ 2) (by positivity)
    have : F.A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (f : ℝ) * (e : ℝ) ^ 2) • F.uR
        = F.A + ((f : ℝ) ^ 3) • F.uL := by
      rw [huRL]; congr 2; ring
    rw [this]; exact hJ3

theorem two_gamma_at_pprime_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ, ∃ i2 i3 : Fin N, i2 ≠ i3 ∧
      Set.range (D.tile i2).pts = {F.A, F.V, F.P} ∧
      Set.range (D.tile i3).pts = {F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} ∧
      (D.tile i2).localAngle F.P = γ ∧ (D.tile i3).localAngle F.P = γ := by
  obtain ⟨F⟩ := frame h
  exact ⟨F, two_gamma_at_pprime F⟩

theorem lemmaG_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ,
      Present D F.K ∨ ∃ M : Plane, IsMirror F.A F.V F.P M ∧ Present D {F.V, F.P, M} := by
  obtain ⟨F⟩ := frame h
  exact ⟨F, TileIdent.lemmaG_frame F⟩

theorem V_pierced_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ,
      TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A)) F.V := by
  obtain ⟨F⟩ := frame h
  exact ⟨F, HFrame.V_pierced F⟩

theorem chain_point_pierced_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ, ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) →
      (∀ i < j, ∃ ε ∈ F.near,
        EdgeIs D ε (F.rpt ((i : ℝ) * (f : ℝ) ^ 2)) (F.rpt (((i : ℝ) + 1) * (f : ℝ) ^ 2))) →
      TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A))
        (F.A + ((j : ℝ) * (f : ℝ) ^ 2) • F.uR) := by
  obtain ⟨F⟩ := frame h
  exact ⟨F, fun j hj hjL hpure => HFrame.chain_point_pierced F j hj hjL hpure⟩

theorem corners_at_pprime_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ, Present D F.K →
      ∃ i2 i3 k' : Fin N, i2 ≠ i3 ∧ (D.tile i2).localAngle F.P = γ ∧
        (D.tile i3).localAngle F.P = γ ∧ (D.tile k').localAngle F.P = β := by
  obtain ⟨F⟩ := frame h
  exact ⟨F, fun hK => HFrame.corners_at_pprime F hK⟩

theorem pprime_band_alpha_T2P_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
    {k : Fin 3} (h : M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ, Present D F.K →
      ∃ (j : Fin N) (Lε : ℝ), 0 < Lε ∧ (∃ ε ∈ F.band, EdgeIs D ε F.P (F.P + Lε • F.uR)) ∧
        (∃ m' : Fin 3, (D.tile j).pts m' = F.P) ∧
        (Lε = (f : ℝ) ^ 2 → (D.tile j).localAngle F.P = α → Present D F.T2P) := by
  obtain ⟨F⟩ := frame h
  exact ⟨F, fun hK => TileIdent.pprime_band_alpha_T2P F hK⟩

end Erdos634.Draft.ApexFrameReal
end PackMod_43_06

section PackMod_43_07
namespace Erdos634.Draft.ModelWitnessE

open Erdos634.Geometry Erdos634.CertCoord Erdos634.BaseBetaTargetCoord Erdos634.Draft.ApexWitness44
open Erdos634.Draft.HalfTurnR3R4Glue (ModelDataE)

noncomputable def cA (e f : ℝ) : ℝ := (2 * f ^ 2 - e ^ 2) / (2 * f ^ 2)
noncomputable def sA (e f : ℝ) : ℝ := Real.sqrt (1 - cA e f ^ 2)

theorem cA_facts {e f : ℝ} (he : 0 < e) (hef : e < f) : 0 < cA e f ∧ cA e f < 1 := by
  have hf : 0 < f := lt_trans he hef
  unfold cA
  constructor
  · apply div_pos _ (by positivity); nlinarith
  · rw [div_lt_one (by positivity)]; nlinarith

theorem sA_facts {e f : ℝ} (he : 0 < e) (hef : e < f) :
    0 < sA e f ∧ sA e f ^ 2 = 1 - cA e f ^ 2 := by
  obtain ⟨h0, h1⟩ := cA_facts he hef
  have hpos : 0 < 1 - cA e f ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩

noncomputable def tileTri (e f : ℝ) (he : 0 < e) (hef : e < f) : Tri :=
  mkTri 0 0 (f ^ 2) 0 ((f ^ 2 - e ^ 2) * cA e f) ((f ^ 2 - e ^ 2) * sA e f) (by
    unfold det3
    have hf : 0 < f := lt_trans he hef
    have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
    have := (sA_facts he hef).1
    have : 0 < f ^ 2 * ((f ^ 2 - e ^ 2) * sA e f) := by positivity
    intro h; nlinarith)

noncomputable def single (T : Tri) : CongruentDissection 1 where
  target := T
  tile := fun _ => T
  covers := by
    show (⋃ _ : Fin 1, T.carrier) = T.carrier
    exact Set.iUnion_const _
  interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  model := T
  tiles_congruent := fun _ => Tri.Congruent.refl T

theorem dist_eq_of_sq {x y : Plane} {s : ℝ} (hs : 0 ≤ s) (h : dist x y ^ 2 = s ^ 2) :
    dist x y = s := (pow_left_inj₀ dist_nonneg hs two_ne_zero).mp h

set_option maxHeartbeats 1000000 in

theorem model_witness {e f : ℝ} (he : 0 < e) (hef : e < f) :
    ModelDataE (single (tileTri e f he hef)) e f (modelAlpha e f) (modelBeta e f)
      (2 * modelAlpha e f + modelBeta e f) := by
  have hf : 0 < f := lt_trans he hef
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
  obtain ⟨hc0, hc1⟩ := cA_facts he hef
  obtain ⟨hs0, hs2⟩ := sA_facts he hef
  set T := tileTri e f he hef with hT
  have p0 : T.pts 0 = mkPt 0 0 := rfl
  have p1 : T.pts 1 = mkPt (f ^ 2) 0 := rfl
  have p2 : T.pts 2 = mkPt ((f ^ 2 - e ^ 2) * cA e f) ((f ^ 2 - e ^ 2) * sA e f) := rfl
  have hcA : 2 * f ^ 2 * cA e f = 2 * f ^ 2 - e ^ 2 := by unfold cA; field_simp
  
  have d01 : dist (T.pts 0) (T.pts 1) = f ^ 2 := by
    rw [p0, p1]; apply dist_eq_of_sq (by positivity); rw [dist_sq_mkPt]; ring
  have d20 : dist (T.pts 2) (T.pts 0) = f ^ 2 - e ^ 2 := by
    rw [p2, p0]; apply dist_eq_of_sq hb.le; rw [dist_sq_mkPt]
    have : ((f ^ 2 - e ^ 2) * cA e f - 0) ^ 2 + ((f ^ 2 - e ^ 2) * sA e f - 0) ^ 2
        = (f ^ 2 - e ^ 2) ^ 2 * (cA e f ^ 2 + sA e f ^ 2) := by ring
    rw [this, hs2]; ring
  have d12 : dist (T.pts 1) (T.pts 2) = e * f := by
    rw [p1, p2]; apply dist_eq_of_sq (by positivity); rw [dist_sq_mkPt]
    have : (f ^ 2 - (f ^ 2 - e ^ 2) * cA e f) ^ 2 + (0 - (f ^ 2 - e ^ 2) * sA e f) ^ 2
        = f ^ 4 - (f ^ 2 - e ^ 2) * (2 * f ^ 2 * cA e f)
          + (f ^ 2 - e ^ 2) ^ 2 * (cA e f ^ 2 + sA e f ^ 2) := by ring
    rw [this, hs2, hcA]; ring
  
  obtain ⟨hβ0, hβ1⟩ := modelBeta_mem he hef
  have hrel := modelAngle_rel e f
  have hα0 : 0 ≤ modelAlpha e f := by unfold modelAlpha; linarith [Real.pi_pos]
  have hαπ : modelAlpha e f ≤ Real.pi := by unfold modelAlpha; linarith [Real.pi_pos]
  have hα : cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = modelAlpha e f := by
    apply cornerAngle_eq_of_cos (a := f ^ 2) (b := f ^ 2 - e ^ 2) (d := e * f)
      (by rw [dist_comm]; exact d01) d20 d12 (by positivity) hb hα0 hαπ
    rw [cos_modelAlpha he hef]
    field_simp; ring
  have hβ : cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) = modelBeta e f := by
    apply cornerAngle_eq_of_cos (a := e * f) (b := f ^ 2) (d := f ^ 2 - e ^ 2)
      (by rw [dist_comm]; exact d12) d01 d20 (by positivity) (by positivity) hβ0.le
      (by linarith [Real.pi_pos])
    rw [cos_modelBeta he hef, baseLen, Nq]
    field_simp; ring
  have hsum := cornerAngle_sum T
  refine ⟨?_, ?_, ?_, hα, hβ, ?_⟩
  · show dist (T.pts (0 + 1)) (T.pts (0 + 2)) = e * f
    exact d12
  · show dist (T.pts (1 + 1)) (T.pts (1 + 2)) = f ^ 2 - e ^ 2
    exact d20
  · show dist (T.pts (2 + 1)) (T.pts (2 + 2)) = f ^ 2
    exact d01
  · show cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = 2 * modelAlpha e f + modelBeta e f
    rw [hα, hβ] at hsum; linarith

theorem m1_fields_witness_2_5 :
    Nat.Coprime 2 5 ∧ 2 ≤ 2 ∧ 2 + 2 ≤ 5 ∧
    ModelDataE (single (tileTri 2 5 (by norm_num) (by norm_num))) ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)
      (modelAlpha ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) (modelBeta ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ))
      (2 * modelAlpha ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ) + modelBeta ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) ∧
    MarchSlots.AngleData (modelAlpha ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) (modelBeta ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ))
      (2 * modelAlpha ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ) + modelBeta ((2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) := by
  refine ⟨by norm_num, le_rfl, by norm_num, ?_, angleData_member 2 5 (by norm_num) (by norm_num)⟩
  have := model_witness (e := ((2 : ℕ) : ℝ)) (f := ((5 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  convert this using 2

end Erdos634.Draft.ModelWitnessE
end PackMod_43_07

