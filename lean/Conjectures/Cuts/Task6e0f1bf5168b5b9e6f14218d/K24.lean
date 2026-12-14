import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd63
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodesLU
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Th63
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd75
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd63n
section
noncomputable section
namespace CutSound.UW63
open CutSound.Word Pilot.Fw63
theorem dvd63 : 63 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
theorem res63 : ClassQ.resB Pilot.LinT.t63 63 = true := by decide +kernel
theorem hus63 : ∀ x < Pilot.LinT.t63.nc, S1DigQ.rowI 63 (Pilot.LinT.t63.res.getD x 0) = Pilot.Q63.us.getD x 0 := by
  have h : Pilot.NodesL.allBelow Pilot.LinT.t63.nc
      (fun x => decide (S1DigQ.rowI 63 (Pilot.LinT.t63.res.getD x 0) = Pilot.Q63.us.getD x 0)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true ((ClassQ.allBelow_iff _ _).mp h x hx)
theorem hp63 : ((List.range Pilot.LinT.t63.nc).map
    (fun x => S1DigQ.rowI 63 (Pilot.LinT.t63.res.getD x 0))).Perm Pilot.Q63.us := by
  have e : (List.range Pilot.LinT.t63.nc).map (fun x => S1DigQ.rowI 63 (Pilot.LinT.t63.res.getD x 0)) =
      Pilot.Q63.us := by
    decide +kernel
  exact (congrArg (fun l => l.Perm Pilot.Q63.us) e).mpr (List.Perm.refl _)
theorem hnc63 : Pilot.LinT.t63.nc = Pilot.Q63.us.length := by decide +kernel
theorem husq : ∀ a ∈ Pilot.Q63.us, a < 63 := (SegPSem.uOk_dec S1G63.uOk).2.2.2.1
theorem hlen63 : Pilot.Q63.us.length * 127 < 2 ^ 26 := (SegPSem.uOk_dec S1G63.uOk).2.2.2.2
theorem FU63 : UWordF.FineU (fun x : Pilot.SegBox Pilot.Q63.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 63 139950 1000000001 175459 526379 2900222 791282 20 29 9 26 Pilot.Q63.us S1G63.segs
    (Pilot.WordsP.hsOf Pilot.Q63.rs) Pilot.S63.l21 where
  cls := fun x hx c hc => S1G63.cls hx hc
  tsl := fun x hx => S1G63.tslice hx
  c128 := fun x hx => Glue63.c128 hx
  hc := Glue63.contig63
  hend := Glue63.end63
  len := Glue63.len63
  ha := Glue63.ha63
  hS := Glue63.hS63
  ehl := S1G63.hl
  els := S1G63.lval
abbrev F63 : ℕ → ℕ := UWordF.fC 29 9 791282 63 139950 1000000001 526379 2900222 175459 Pilot.Q63.us
theorem hf0 : f0.val = F63 0 := f0.property.trans (UWordF.fineU_of FU63 (c := 0) (by decide) (by norm_num))
theorem hf1 : f1.val = F63 1 := f1.property.trans (UWordF.fineU_of FU63 (c := 1) (by decide) (by norm_num))
theorem hf2 : f2.val = F63 2 := f2.property.trans (UWordF.fineU_of FU63 (c := 2) (by decide) (by norm_num))
theorem hf3 : f3.val = F63 3 := f3.property.trans (UWordF.fineU_of FU63 (c := 3) (by decide) (by norm_num))
theorem hf4 : f4.val = F63 4 := f4.property.trans (UWordF.fineU_of FU63 (c := 4) (by decide) (by norm_num))
theorem hf5 : f5.val = F63 5 := f5.property.trans (UWordF.fineU_of FU63 (c := 5) (by decide) (by norm_num))
theorem hf6 : f6.val = F63 6 := f6.property.trans (UWordF.fineU_of FU63 (c := 6) (by decide) (by norm_num))
theorem hf7 : f7.val = F63 7 := f7.property.trans (UWordF.fineU_of FU63 (c := 7) (by decide) (by norm_num))
theorem hf8 : f8.val = F63 8 := f8.property.trans (UWordF.fineU_of FU63 (c := 8) (by decide) (by norm_num))
theorem hf9 : f9.val = F63 9 := f9.property.trans (UWordF.fineU_of FU63 (c := 9) (by decide) (by norm_num))
theorem hf10 : f10.val = F63 10 := f10.property.trans (UWordF.fineU_of FU63 (c := 10) (by decide) (by norm_num))
theorem hf11 : f11.val = F63 11 := f11.property.trans (UWordF.fineU_of FU63 (c := 11) (by decide) (by norm_num))
theorem hf12 : f12.val = F63 12 := f12.property.trans (UWordF.fineU_of FU63 (c := 12) (by decide) (by norm_num))
theorem hf13 : f13.val = F63 13 := f13.property.trans (UWordF.fineU_of FU63 (c := 13) (by decide) (by norm_num))
theorem hf14 : f14.val = F63 14 := f14.property.trans (UWordF.fineU_of FU63 (c := 14) (by decide) (by norm_num))
theorem hf15 : f15.val = F63 15 := f15.property.trans (UWordF.fineU_of FU63 (c := 15) (by decide) (by norm_num))
theorem hf16 : f16.val = F63 16 := f16.property.trans (UWordF.fineU_of FU63 (c := 16) (by decide) (by norm_num))
theorem hf17 : f17.val = F63 17 := f17.property.trans (UWordF.fineU_of FU63 (c := 17) (by decide) (by norm_num))
theorem hf18 : f18.val = F63 18 := f18.property.trans (UWordF.fineU_of FU63 (c := 18) (by decide) (by norm_num))
theorem hf19 : f19.val = F63 19 := f19.property.trans (UWordF.fineU_of FU63 (c := 19) (by decide) (by norm_num))
theorem hf20 : f20.val = F63 20 := f20.property.trans (UWordF.fineU_of FU63 (c := 20) (by decide) (by norm_num))
theorem hf21 : f21.val = F63 21 := f21.property.trans (UWordF.fineU_of FU63 (c := 21) (by decide) (by norm_num))
theorem hf22 : f22.val = F63 22 := f22.property.trans (UWordF.fineU_of FU63 (c := 22) (by decide) (by norm_num))
theorem hf23 : f23.val = F63 23 := f23.property.trans (UWordF.fineU_of FU63 (c := 23) (by decide) (by norm_num))
theorem hf24 : f24.val = F63 24 := f24.property.trans (UWordF.fineU_of FU63 (c := 24) (by decide) (by norm_num))
theorem hf25 : f25.val = F63 25 := f25.property.trans (UWordF.fineU_of FU63 (c := 25) (by decide) (by norm_num))
theorem hf26 : f26.val = F63 26 := f26.property.trans (UWordF.fineU_of FU63 (c := 26) (by decide) (by norm_num))
theorem hf27 : f27.val = F63 27 := f27.property.trans (UWordF.fineU_of FU63 (c := 27) (by decide) (by norm_num))
theorem hf28 : f28.val = F63 28 := f28.property.trans (UWordF.fineU_of FU63 (c := 28) (by decide) (by norm_num))
theorem hf29 : f29.val = F63 29 := f29.property.trans (UWordF.fineU_of FU63 (c := 29) (by decide) (by norm_num))
theorem hf30 : f30.val = F63 30 := f30.property.trans (UWordF.fineU_of FU63 (c := 30) (by decide) (by norm_num))
theorem hf31 : f31.val = F63 31 := f31.property.trans (UWordF.fineU_of FU63 (c := 31) (by decide) (by norm_num))
theorem hf32 : f32.val = F63 32 := f32.property.trans (UWordF.fineU_of FU63 (c := 32) (by decide) (by norm_num))
theorem hf33 : f33.val = F63 33 := f33.property.trans (UWordF.fineU_of FU63 (c := 33) (by decide) (by norm_num))
theorem hf34 : f34.val = F63 34 := f34.property.trans (UWordF.fineU_of FU63 (c := 34) (by decide) (by norm_num))
theorem hf35 : f35.val = F63 35 := f35.property.trans (UWordF.fineU_of FU63 (c := 35) (by decide) (by norm_num))
theorem hc63 : ∀ x < Pilot.LinT.t63.nc, ∀ J, 526379 ≤ J → J < 2900222 →
    SegQ.fcntQ 63 139950 1000000001 (Pilot.Q63.us.getD x 0) J < 128 :=
  fun x hx _ h1 h2 => UWordF.cnt128_of FU63 husq (by rw [← hnc63]; exact hx) h1 h2
theorem rcG {j : ℕ} {P N : List ℕ} (hS : UWordF.sgnB Pilot.LinT.t63 j P N = true) (hN : N ≠ []) :
    UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487
      (UWordF.cwr 1045487 29 9 791282 484730 (P.map F63) (N.map F63)) j :=
  UWordF.repC5 res63 dvd63 (by decide) hus63 Glue63.WC63 (by norm_num) (by decide +kernel) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hc63 hS hN
theorem wr0 : Pilot.Q63.wr 0 = UWordF.twr 26 791282 484730 fT.val := rfl
theorem wr1 : Pilot.Q63.wr 1 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f4.val, f7.val, f11.val, f12.val, f16.val, f19.val, f23.val, f24.val, f28.val, f31.val, f35.val]
    [f1.val, f3.val, f8.val, f10.val, f13.val, f15.val, f20.val, f22.val, f25.val, f27.val, f32.val, f34.val] := rfl
theorem wr2 : Pilot.Q63.wr 2 = UWordF.cwr 1045487 29 9 791282 484730
    [f2.val, f5.val, f6.val, f9.val, f14.val, f17.val, f18.val, f21.val, f26.val, f29.val, f30.val, f33.val]
    [f1.val, f3.val, f8.val, f10.val, f13.val, f15.val, f20.val, f22.val, f25.val, f27.val, f32.val, f34.val] := rfl
theorem wr3 : Pilot.Q63.wr 3 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f4.val, f5.val, f9.val, f10.val, f15.val, f20.val, f25.val, f26.val, f30.val, f31.val, f35.val]
    [f1.val, f6.val, f8.val, f11.val, f14.val, f16.val, f19.val, f21.val, f24.val, f27.val, f29.val, f34.val] := rfl
theorem wr4 : Pilot.Q63.wr 4 = UWordF.cwr 1045487 29 9 791282 484730
    [f2.val, f3.val, f7.val, f12.val, f13.val, f17.val, f18.val, f22.val, f23.val, f28.val, f32.val, f33.val]
    [f1.val, f6.val, f8.val, f11.val, f14.val, f16.val, f19.val, f21.val, f24.val, f27.val, f29.val, f34.val] := rfl
theorem wr5 : Pilot.Q63.wr 5 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f2.val, f4.val, f8.val, f17.val, f18.val, f27.val, f31.val, f33.val, f34.val, f35.val]
    [f3.val, f5.val, f9.val, f11.val, f13.val, f16.val, f19.val, f22.val, f24.val, f26.val, f30.val, f32.val] := rfl
theorem wr6 : Pilot.Q63.wr 6 = UWordF.cwr 1045487 29 9 791282 484730
    [f6.val, f7.val, f10.val, f12.val, f14.val, f15.val, f20.val, f21.val, f23.val, f25.val, f28.val, f29.val]
    [f3.val, f5.val, f9.val, f11.val, f13.val, f16.val, f19.val, f22.val, f24.val, f26.val, f30.val, f32.val] := rfl
theorem wr7 : Pilot.Q63.wr 7 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f2.val, f3.val, f4.val, f5.val, f8.val, f9.val, f11.val, f18.val, f19.val, f22.val]
    [f13.val, f16.val, f17.val, f24.val, f26.val, f27.val, f30.val, f31.val, f32.val, f33.val, f34.val, f35.val] := rfl
theorem wr8 : Pilot.Q63.wr 8 = UWordF.cwr 1045487 29 9 791282 484730
    [f3.val, f5.val, f6.val, f9.val, f11.val, f12.val, f14.val, f19.val, f20.val, f22.val, f25.val, f28.val]
    [f7.val, f10.val, f13.val, f15.val, f16.val, f21.val, f23.val, f24.val, f26.val, f29.val, f30.val, f32.val] := rfl
theorem wr9 : Pilot.Q63.wr 9 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f6.val, f9.val, f15.val, f16.val, f19.val, f20.val, f26.val, f29.val, f34.val, f35.val]
    [f4.val, f5.val, f8.val, f10.val, f11.val, f14.val, f21.val, f24.val, f25.val, f27.val, f30.val, f31.val] := rfl
theorem wr10 : Pilot.Q63.wr 10 = UWordF.cwr 1045487 29 9 791282 484730
    [f1.val, f2.val, f3.val, f6.val, f12.val, f16.val, f19.val, f23.val, f29.val, f32.val, f33.val, f34.val]
    [f7.val, f8.val, f11.val, f13.val, f14.val, f17.val, f18.val, f21.val, f22.val, f24.val, f27.val, f28.val] := rfl
theorem wr11 : Pilot.Q63.wr 11 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f5.val, f6.val, f10.val, f11.val, f16.val, f20.val, f21.val, f26.val, f27.val, f31.val]
    [f4.val, f8.val, f9.val, f14.val, f15.val, f19.val, f24.val, f25.val, f29.val, f30.val, f34.val, f35.val] := rfl
theorem wr12 : Pilot.Q63.wr 12 = UWordF.cwr 1045487 29 9 791282 484730
    [f1.val, f2.val, f6.val, f7.val, f11.val, f12.val, f16.val, f17.val, f21.val, f22.val, f27.val, f32.val]
    [f3.val, f8.val, f13.val, f14.val, f18.val, f19.val, f23.val, f24.val, f28.val, f29.val, f33.val, f34.val] := rfl
theorem wr13 : Pilot.Q63.wr 13 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f2.val, f5.val, f8.val, f13.val, f16.val, f19.val, f22.val, f27.val, f30.val, f33.val, f35.val]
    [f1.val, f3.val, f4.val, f9.val, f11.val, f17.val, f18.val, f24.val, f26.val, f31.val, f32.val, f34.val] := rfl
theorem wr14 : Pilot.Q63.wr 14 = UWordF.cwr 1045487 29 9 791282 484730
    [f5.val, f12.val, f13.val, f14.val, f15.val, f16.val, f19.val, f20.val, f21.val, f22.val, f23.val, f30.val]
    [f3.val, f6.val, f7.val, f9.val, f10.val, f11.val, f24.val, f25.val, f26.val, f28.val, f29.val, f32.val] := rfl
theorem wr15 : Pilot.Q63.wr 15 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f4.val, f5.val, f6.val, f7.val, f9.val, f13.val, f14.val, f23.val, f27.val, f32.val, f34.val]
    [f1.val, f3.val, f8.val, f12.val, f21.val, f22.val, f26.val, f28.val, f29.val, f30.val, f31.val, f35.val] := rfl
theorem wr16 : Pilot.Q63.wr 16 = UWordF.cwr 1045487 29 9 791282 484730
    [f2.val, f5.val, f7.val, f9.val, f16.val, f18.val, f20.val, f23.val, f24.val, f25.val, f27.val, f34.val]
    [f1.val, f8.val, f10.val, f11.val, f12.val, f15.val, f17.val, f19.val, f26.val, f28.val, f30.val, f33.val] := rfl
theorem wr17 : Pilot.Q63.wr 17 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f3.val, f4.val, f6.val, f13.val, f14.val, f21.val, f22.val, f29.val, f31.val, f32.val, f35.val]
    [f1.val, f5.val, f7.val, f8.val, f9.val, f12.val, f23.val, f26.val, f27.val, f28.val, f30.val, f34.val] := rfl
theorem wr18 : Pilot.Q63.wr 18 = UWordF.cwr 1045487 29 9 791282 484730
    [f2.val, f10.val, f11.val, f15.val, f16.val, f17.val, f18.val, f19.val, f20.val, f24.val, f25.val, f33.val]
    [f1.val, f5.val, f7.val, f8.val, f9.val, f12.val, f23.val, f26.val, f27.val, f28.val, f30.val, f34.val] := rfl
theorem wr19 : Pilot.Q63.wr 19 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f3.val, f7.val, f12.val, f13.val, f15.val, f19.val, f24.val, f25.val, f27.val, f31.val]
    [f4.val, f8.val, f10.val, f11.val, f16.val, f20.val, f22.val, f23.val, f28.val, f32.val, f34.val, f35.val] := rfl
theorem wr20 : Pilot.Q63.wr 20 = UWordF.cwr 1045487 29 9 791282 484730
    [f1.val, f2.val, f3.val, f5.val, f13.val, f14.val, f15.val, f17.val, f25.val, f26.val, f27.val, f29.val]
    [f6.val, f8.val, f9.val, f10.val, f18.val, f20.val, f21.val, f22.val, f30.val, f32.val, f33.val, f34.val] := rfl
theorem wr21 : Pilot.Q63.wr 21 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f3.val, f5.val, f7.val, f14.val, f21.val, f28.val, f30.val, f32.val, f34.val, f35.val]
    [f4.val, f6.val, f8.val, f9.val, f12.val, f13.val, f22.val, f23.val, f26.val, f27.val, f29.val, f31.val] := rfl
theorem wr22 : Pilot.Q63.wr 22 = UWordF.cwr 1045487 29 9 791282 484730
    [f1.val, f2.val, f5.val, f7.val, f11.val, f15.val, f20.val, f24.val, f28.val, f30.val, f33.val, f34.val]
    [f8.val, f9.val, f10.val, f12.val, f16.val, f17.val, f18.val, f19.val, f23.val, f25.val, f26.val, f27.val] := rfl
theorem wr23 : Pilot.Q63.wr 23 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f10.val, f11.val, f12.val, f13.val, f22.val, f23.val, f24.val, f25.val, f34.val, f35.val]
    [f3.val, f4.val, f7.val, f8.val, f15.val, f16.val, f19.val, f20.val, f27.val, f28.val, f31.val, f32.val] := rfl
theorem wr24 : Pilot.Q63.wr 24 = UWordF.cwr 1045487 29 9 791282 484730
    [f1.val, f2.val, f9.val, f10.val, f13.val, f14.val, f21.val, f22.val, f25.val, f26.val, f33.val, f34.val]
    [f3.val, f5.val, f6.val, f8.val, f15.val, f17.val, f18.val, f20.val, f27.val, f29.val, f30.val, f32.val] := rfl
theorem wr25 : Pilot.Q63.wr 25 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f9.val, f14.val, f22.val, f23.val, f27.val, f28.val, f29.val, f30.val, f31.val, f32.val]
    [f3.val, f4.val, f5.val, f6.val, f7.val, f8.val, f12.val, f13.val, f21.val, f26.val, f34.val, f35.val] := rfl
theorem wr26 : Pilot.Q63.wr 26 = UWordF.cwr 1045487 29 9 791282 484730
    [f1.val, f2.val, f9.val, f10.val, f17.val, f19.val, f20.val, f23.val, f24.val, f27.val, f28.val, f30.val]
    [f5.val, f7.val, f8.val, f11.val, f12.val, f15.val, f16.val, f18.val, f25.val, f26.val, f33.val, f34.val] := rfl
theorem wr27 : Pilot.Q63.wr 27 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f3.val, f4.val, f10.val, f12.val, f15.val, f16.val, f22.val, f24.val, f27.val, f28.val, f34.val]
    [f1.val, f7.val, f8.val, f11.val, f13.val, f19.val, f20.val, f23.val, f25.val, f31.val, f32.val, f35.val] := rfl
theorem wr28 : Pilot.Q63.wr 28 = UWordF.cwr 1045487 29 9 791282 484730
    [f2.val, f3.val, f6.val, f10.val, f14.val, f15.val, f18.val, f22.val, f26.val, f27.val, f30.val, f34.val]
    [f1.val, f5.val, f8.val, f9.val, f13.val, f17.val, f20.val, f21.val, f25.val, f29.val, f32.val, f33.val] := rfl
theorem wr29 : Pilot.Q63.wr 29 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f2.val, f3.val, f8.val, f9.val, f11.val, f13.val, f16.val, f17.val, f30.val, f31.val, f34.val]
    [f1.val, f4.val, f5.val, f18.val, f19.val, f22.val, f24.val, f26.val, f27.val, f32.val, f33.val, f35.val] := rfl
theorem wr30 : Pilot.Q63.wr 30 = UWordF.cwr 1045487 29 9 791282 484730
    [f3.val, f7.val, f9.val, f10.val, f11.val, f12.val, f13.val, f14.val, f16.val, f20.val, f29.val, f30.val]
    [f5.val, f6.val, f15.val, f19.val, f21.val, f22.val, f23.val, f24.val, f25.val, f26.val, f28.val, f32.val] := rfl
theorem wr31 : Pilot.Q63.wr 31 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f4.val, f11.val, f19.val, f20.val, f21.val, f25.val, f26.val, f27.val, f29.val, f30.val, f34.val]
    [f1.val, f5.val, f6.val, f8.val, f9.val, f10.val, f14.val, f15.val, f16.val, f24.val, f31.val, f35.val] := rfl
theorem wr32 : Pilot.Q63.wr 32 = UWordF.cwr 1045487 29 9 791282 484730
    [f2.val, f11.val, f12.val, f13.val, f18.val, f19.val, f21.val, f27.val, f28.val, f29.val, f32.val, f34.val]
    [f1.val, f3.val, f6.val, f7.val, f8.val, f14.val, f16.val, f17.val, f22.val, f23.val, f24.val, f33.val] := rfl
theorem wr33 : Pilot.Q63.wr 33 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f1.val, f2.val, f4.val, f6.val, f8.val, f12.val, f13.val, f14.val, f16.val, f18.val, f20.val, f24.val,
      f25.val, f26.val, f28.val, f30.val, f32.val]
    [f3.val, f5.val, f7.val, f9.val, f10.val, f11.val, f15.val, f17.val, f19.val, f21.val, f22.val, f23.val, f27.val,
      f29.val, f31.val, f33.val, f34.val, f35.val] := rfl
theorem wr34 : Pilot.Q63.wr 34 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f2.val, f5.val, f7.val, f8.val, f10.val, f12.val, f14.val, f17.val, f19.val, f20.val, f22.val, f24.val,
      f26.val, f29.val, f31.val, f32.val, f34.val]
    [f1.val, f3.val, f4.val, f6.val, f9.val, f11.val, f13.val, f15.val, f16.val, f18.val, f21.val, f23.val, f25.val,
      f27.val, f28.val, f30.val, f33.val, f35.val] := rfl
theorem wr35 : Pilot.Q63.wr 35 = UWordF.cwr 1045487 29 9 791282 484730
    [f0.val, f2.val, f3.val, f8.val, f9.val, f11.val, f12.val, f14.val, f15.val, f20.val, f21.val, f23.val, f24.val,
      f26.val, f27.val, f32.val, f33.val, f35.val]
    [f1.val, f4.val, f5.val, f6.val, f7.val, f10.val, f13.val, f16.val, f17.val, f18.val, f19.val, f22.val, f25.val,
      f28.val, f29.val, f30.val, f31.val, f34.val] := rfl
theorem sg1 : UWordF.sgnB Pilot.LinT.t63 1 [0, 4, 7, 11, 12, 16, 19, 23, 24, 28, 31, 35]
    [1, 3, 8, 10, 13, 15, 20, 22, 25, 27, 32, 34] = true := by decide +kernel
theorem sg2 : UWordF.sgnB Pilot.LinT.t63 2 [2, 5, 6, 9, 14, 17, 18, 21, 26, 29, 30, 33]
    [1, 3, 8, 10, 13, 15, 20, 22, 25, 27, 32, 34] = true := by decide +kernel
theorem sg3 : UWordF.sgnB Pilot.LinT.t63 3 [0, 4, 5, 9, 10, 15, 20, 25, 26, 30, 31, 35]
    [1, 6, 8, 11, 14, 16, 19, 21, 24, 27, 29, 34] = true := by decide +kernel
theorem sg4 : UWordF.sgnB Pilot.LinT.t63 4 [2, 3, 7, 12, 13, 17, 18, 22, 23, 28, 32, 33]
    [1, 6, 8, 11, 14, 16, 19, 21, 24, 27, 29, 34] = true := by decide +kernel
theorem sg5 : UWordF.sgnB Pilot.LinT.t63 5 [0, 1, 2, 4, 8, 17, 18, 27, 31, 33, 34, 35]
    [3, 5, 9, 11, 13, 16, 19, 22, 24, 26, 30, 32] = true := by decide +kernel
theorem sg6 : UWordF.sgnB Pilot.LinT.t63 6 [6, 7, 10, 12, 14, 15, 20, 21, 23, 25, 28, 29]
    [3, 5, 9, 11, 13, 16, 19, 22, 24, 26, 30, 32] = true := by decide +kernel
theorem sg7 : UWordF.sgnB Pilot.LinT.t63 7 [0, 1, 2, 3, 4, 5, 8, 9, 11, 18, 19, 22]
    [13, 16, 17, 24, 26, 27, 30, 31, 32, 33, 34, 35] = true := by decide +kernel
theorem sg8 : UWordF.sgnB Pilot.LinT.t63 8 [3, 5, 6, 9, 11, 12, 14, 19, 20, 22, 25, 28]
    [7, 10, 13, 15, 16, 21, 23, 24, 26, 29, 30, 32] = true := by decide +kernel
theorem sg9 : UWordF.sgnB Pilot.LinT.t63 9 [0, 1, 6, 9, 15, 16, 19, 20, 26, 29, 34, 35]
    [4, 5, 8, 10, 11, 14, 21, 24, 25, 27, 30, 31] = true := by decide +kernel
theorem sg10 : UWordF.sgnB Pilot.LinT.t63 10 [1, 2, 3, 6, 12, 16, 19, 23, 29, 32, 33, 34]
    [7, 8, 11, 13, 14, 17, 18, 21, 22, 24, 27, 28] = true := by decide +kernel
theorem sg11 : UWordF.sgnB Pilot.LinT.t63 11 [0, 1, 5, 6, 10, 11, 16, 20, 21, 26, 27, 31]
    [4, 8, 9, 14, 15, 19, 24, 25, 29, 30, 34, 35] = true := by decide +kernel
theorem sg12 : UWordF.sgnB Pilot.LinT.t63 12 [1, 2, 6, 7, 11, 12, 16, 17, 21, 22, 27, 32]
    [3, 8, 13, 14, 18, 19, 23, 24, 28, 29, 33, 34] = true := by decide +kernel
theorem sg13 : UWordF.sgnB Pilot.LinT.t63 13 [0, 2, 5, 8, 13, 16, 19, 22, 27, 30, 33, 35]
    [1, 3, 4, 9, 11, 17, 18, 24, 26, 31, 32, 34] = true := by decide +kernel
theorem sg14 : UWordF.sgnB Pilot.LinT.t63 14 [5, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 30]
    [3, 6, 7, 9, 10, 11, 24, 25, 26, 28, 29, 32] = true := by decide +kernel
theorem sg15 : UWordF.sgnB Pilot.LinT.t63 15 [0, 4, 5, 6, 7, 9, 13, 14, 23, 27, 32, 34]
    [1, 3, 8, 12, 21, 22, 26, 28, 29, 30, 31, 35] = true := by decide +kernel
theorem sg16 : UWordF.sgnB Pilot.LinT.t63 16 [2, 5, 7, 9, 16, 18, 20, 23, 24, 25, 27, 34]
    [1, 8, 10, 11, 12, 15, 17, 19, 26, 28, 30, 33] = true := by decide +kernel
theorem sg17 : UWordF.sgnB Pilot.LinT.t63 17 [0, 3, 4, 6, 13, 14, 21, 22, 29, 31, 32, 35]
    [1, 5, 7, 8, 9, 12, 23, 26, 27, 28, 30, 34] = true := by decide +kernel
theorem sg18 : UWordF.sgnB Pilot.LinT.t63 18 [2, 10, 11, 15, 16, 17, 18, 19, 20, 24, 25, 33]
    [1, 5, 7, 8, 9, 12, 23, 26, 27, 28, 30, 34] = true := by decide +kernel
theorem sg19 : UWordF.sgnB Pilot.LinT.t63 19 [0, 1, 3, 7, 12, 13, 15, 19, 24, 25, 27, 31]
    [4, 8, 10, 11, 16, 20, 22, 23, 28, 32, 34, 35] = true := by decide +kernel
theorem sg20 : UWordF.sgnB Pilot.LinT.t63 20 [1, 2, 3, 5, 13, 14, 15, 17, 25, 26, 27, 29]
    [6, 8, 9, 10, 18, 20, 21, 22, 30, 32, 33, 34] = true := by decide +kernel
theorem sg21 : UWordF.sgnB Pilot.LinT.t63 21 [0, 1, 3, 5, 7, 14, 21, 28, 30, 32, 34, 35]
    [4, 6, 8, 9, 12, 13, 22, 23, 26, 27, 29, 31] = true := by decide +kernel
theorem sg22 : UWordF.sgnB Pilot.LinT.t63 22 [1, 2, 5, 7, 11, 15, 20, 24, 28, 30, 33, 34]
    [8, 9, 10, 12, 16, 17, 18, 19, 23, 25, 26, 27] = true := by decide +kernel
theorem sg23 : UWordF.sgnB Pilot.LinT.t63 23 [0, 1, 10, 11, 12, 13, 22, 23, 24, 25, 34, 35]
    [3, 4, 7, 8, 15, 16, 19, 20, 27, 28, 31, 32] = true := by decide +kernel
theorem sg24 : UWordF.sgnB Pilot.LinT.t63 24 [1, 2, 9, 10, 13, 14, 21, 22, 25, 26, 33, 34]
    [3, 5, 6, 8, 15, 17, 18, 20, 27, 29, 30, 32] = true := by decide +kernel
theorem sg25 : UWordF.sgnB Pilot.LinT.t63 25 [0, 1, 9, 14, 22, 23, 27, 28, 29, 30, 31, 32]
    [3, 4, 5, 6, 7, 8, 12, 13, 21, 26, 34, 35] = true := by decide +kernel
theorem sg26 : UWordF.sgnB Pilot.LinT.t63 26 [1, 2, 9, 10, 17, 19, 20, 23, 24, 27, 28, 30]
    [5, 7, 8, 11, 12, 15, 16, 18, 25, 26, 33, 34] = true := by decide +kernel
theorem sg27 : UWordF.sgnB Pilot.LinT.t63 27 [0, 3, 4, 10, 12, 15, 16, 22, 24, 27, 28, 34]
    [1, 7, 8, 11, 13, 19, 20, 23, 25, 31, 32, 35] = true := by decide +kernel
theorem sg28 : UWordF.sgnB Pilot.LinT.t63 28 [2, 3, 6, 10, 14, 15, 18, 22, 26, 27, 30, 34]
    [1, 5, 8, 9, 13, 17, 20, 21, 25, 29, 32, 33] = true := by decide +kernel
theorem sg29 : UWordF.sgnB Pilot.LinT.t63 29 [0, 2, 3, 8, 9, 11, 13, 16, 17, 30, 31, 34]
    [1, 4, 5, 18, 19, 22, 24, 26, 27, 32, 33, 35] = true := by decide +kernel
theorem sg30 : UWordF.sgnB Pilot.LinT.t63 30 [3, 7, 9, 10, 11, 12, 13, 14, 16, 20, 29, 30]
    [5, 6, 15, 19, 21, 22, 23, 24, 25, 26, 28, 32] = true := by decide +kernel
theorem sg31 : UWordF.sgnB Pilot.LinT.t63 31 [0, 4, 11, 19, 20, 21, 25, 26, 27, 29, 30, 34]
    [1, 5, 6, 8, 9, 10, 14, 15, 16, 24, 31, 35] = true := by decide +kernel
theorem sg32 : UWordF.sgnB Pilot.LinT.t63 32 [2, 11, 12, 13, 18, 19, 21, 27, 28, 29, 32, 34]
    [1, 3, 6, 7, 8, 14, 16, 17, 22, 23, 24, 33] = true := by decide +kernel
theorem sg33 : UWordF.sgnB Pilot.LinT.t63 33 [0, 1, 2, 4, 6, 8, 12, 13, 14, 16, 18, 20, 24, 25, 26, 28, 30, 32]
    [3, 5, 7, 9, 10, 11, 15, 17, 19, 21, 22, 23, 27, 29, 31, 33, 34, 35] = true := by decide +kernel
theorem sg34 : UWordF.sgnB Pilot.LinT.t63 34 [0, 2, 5, 7, 8, 10, 12, 14, 17, 19, 20, 22, 24, 26, 29, 31, 32, 34]
    [1, 3, 4, 6, 9, 11, 13, 15, 16, 18, 21, 23, 25, 27, 28, 30, 33, 35] = true := by decide +kernel
theorem sg35 : UWordF.sgnB Pilot.LinT.t63 35 [0, 2, 3, 8, 9, 11, 12, 14, 15, 20, 21, 23, 24, 26, 27, 32, 33, 35]
    [1, 4, 5, 6, 7, 10, 13, 16, 17, 18, 19, 22, 25, 28, 29, 30, 31, 34] = true := by decide +kernel
theorem rc1 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 1) 1 :=
  UWordF.repW (rcG sg1 (by decide)) wr1
    ⟨hf0, hf4, hf7, hf11, hf12, hf16, hf19, hf23, hf24, hf28, hf31, hf35, trivial⟩
    ⟨hf1, hf3, hf8, hf10, hf13, hf15, hf20, hf22, hf25, hf27, hf32, hf34, trivial⟩
theorem rc2 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 2) 2 :=
  UWordF.repW (rcG sg2 (by decide)) wr2
    ⟨hf2, hf5, hf6, hf9, hf14, hf17, hf18, hf21, hf26, hf29, hf30, hf33, trivial⟩
    ⟨hf1, hf3, hf8, hf10, hf13, hf15, hf20, hf22, hf25, hf27, hf32, hf34, trivial⟩
theorem rc3 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 3) 3 :=
  UWordF.repW (rcG sg3 (by decide)) wr3
    ⟨hf0, hf4, hf5, hf9, hf10, hf15, hf20, hf25, hf26, hf30, hf31, hf35, trivial⟩
    ⟨hf1, hf6, hf8, hf11, hf14, hf16, hf19, hf21, hf24, hf27, hf29, hf34, trivial⟩
theorem rc4 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 4) 4 :=
  UWordF.repW (rcG sg4 (by decide)) wr4
    ⟨hf2, hf3, hf7, hf12, hf13, hf17, hf18, hf22, hf23, hf28, hf32, hf33, trivial⟩
    ⟨hf1, hf6, hf8, hf11, hf14, hf16, hf19, hf21, hf24, hf27, hf29, hf34, trivial⟩
theorem rc5 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 5) 5 :=
  UWordF.repW (rcG sg5 (by decide)) wr5
    ⟨hf0, hf1, hf2, hf4, hf8, hf17, hf18, hf27, hf31, hf33, hf34, hf35, trivial⟩
    ⟨hf3, hf5, hf9, hf11, hf13, hf16, hf19, hf22, hf24, hf26, hf30, hf32, trivial⟩
theorem rc6 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 6) 6 :=
  UWordF.repW (rcG sg6 (by decide)) wr6
    ⟨hf6, hf7, hf10, hf12, hf14, hf15, hf20, hf21, hf23, hf25, hf28, hf29, trivial⟩
    ⟨hf3, hf5, hf9, hf11, hf13, hf16, hf19, hf22, hf24, hf26, hf30, hf32, trivial⟩
theorem rc7 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 7) 7 :=
  UWordF.repW (rcG sg7 (by decide)) wr7
    ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf8, hf9, hf11, hf18, hf19, hf22, trivial⟩
    ⟨hf13, hf16, hf17, hf24, hf26, hf27, hf30, hf31, hf32, hf33, hf34, hf35, trivial⟩
theorem rc8 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 8) 8 :=
  UWordF.repW (rcG sg8 (by decide)) wr8
    ⟨hf3, hf5, hf6, hf9, hf11, hf12, hf14, hf19, hf20, hf22, hf25, hf28, trivial⟩
    ⟨hf7, hf10, hf13, hf15, hf16, hf21, hf23, hf24, hf26, hf29, hf30, hf32, trivial⟩
theorem rc9 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 9) 9 :=
  UWordF.repW (rcG sg9 (by decide)) wr9
    ⟨hf0, hf1, hf6, hf9, hf15, hf16, hf19, hf20, hf26, hf29, hf34, hf35, trivial⟩
    ⟨hf4, hf5, hf8, hf10, hf11, hf14, hf21, hf24, hf25, hf27, hf30, hf31, trivial⟩
theorem rc10 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 10) 10 :=
  UWordF.repW (rcG sg10 (by decide)) wr10
    ⟨hf1, hf2, hf3, hf6, hf12, hf16, hf19, hf23, hf29, hf32, hf33, hf34, trivial⟩
    ⟨hf7, hf8, hf11, hf13, hf14, hf17, hf18, hf21, hf22, hf24, hf27, hf28, trivial⟩
theorem rc11 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 11) 11 :=
  UWordF.repW (rcG sg11 (by decide)) wr11
    ⟨hf0, hf1, hf5, hf6, hf10, hf11, hf16, hf20, hf21, hf26, hf27, hf31, trivial⟩
    ⟨hf4, hf8, hf9, hf14, hf15, hf19, hf24, hf25, hf29, hf30, hf34, hf35, trivial⟩
theorem rc12 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 12) 12 :=
  UWordF.repW (rcG sg12 (by decide)) wr12
    ⟨hf1, hf2, hf6, hf7, hf11, hf12, hf16, hf17, hf21, hf22, hf27, hf32, trivial⟩
    ⟨hf3, hf8, hf13, hf14, hf18, hf19, hf23, hf24, hf28, hf29, hf33, hf34, trivial⟩
theorem rc13 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 13) 13 :=
  UWordF.repW (rcG sg13 (by decide)) wr13
    ⟨hf0, hf2, hf5, hf8, hf13, hf16, hf19, hf22, hf27, hf30, hf33, hf35, trivial⟩
    ⟨hf1, hf3, hf4, hf9, hf11, hf17, hf18, hf24, hf26, hf31, hf32, hf34, trivial⟩
theorem rc14 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 14) 14 :=
  UWordF.repW (rcG sg14 (by decide)) wr14
    ⟨hf5, hf12, hf13, hf14, hf15, hf16, hf19, hf20, hf21, hf22, hf23, hf30, trivial⟩
    ⟨hf3, hf6, hf7, hf9, hf10, hf11, hf24, hf25, hf26, hf28, hf29, hf32, trivial⟩
theorem rc15 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 15) 15 :=
  UWordF.repW (rcG sg15 (by decide)) wr15
    ⟨hf0, hf4, hf5, hf6, hf7, hf9, hf13, hf14, hf23, hf27, hf32, hf34, trivial⟩
    ⟨hf1, hf3, hf8, hf12, hf21, hf22, hf26, hf28, hf29, hf30, hf31, hf35, trivial⟩
theorem rc16 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 16) 16 :=
  UWordF.repW (rcG sg16 (by decide)) wr16
    ⟨hf2, hf5, hf7, hf9, hf16, hf18, hf20, hf23, hf24, hf25, hf27, hf34, trivial⟩
    ⟨hf1, hf8, hf10, hf11, hf12, hf15, hf17, hf19, hf26, hf28, hf30, hf33, trivial⟩
theorem rc17 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 17) 17 :=
  UWordF.repW (rcG sg17 (by decide)) wr17
    ⟨hf0, hf3, hf4, hf6, hf13, hf14, hf21, hf22, hf29, hf31, hf32, hf35, trivial⟩
    ⟨hf1, hf5, hf7, hf8, hf9, hf12, hf23, hf26, hf27, hf28, hf30, hf34, trivial⟩
theorem rc18 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 18) 18 :=
  UWordF.repW (rcG sg18 (by decide)) wr18
    ⟨hf2, hf10, hf11, hf15, hf16, hf17, hf18, hf19, hf20, hf24, hf25, hf33, trivial⟩
    ⟨hf1, hf5, hf7, hf8, hf9, hf12, hf23, hf26, hf27, hf28, hf30, hf34, trivial⟩
theorem rc19 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 19) 19 :=
  UWordF.repW (rcG sg19 (by decide)) wr19
    ⟨hf0, hf1, hf3, hf7, hf12, hf13, hf15, hf19, hf24, hf25, hf27, hf31, trivial⟩
    ⟨hf4, hf8, hf10, hf11, hf16, hf20, hf22, hf23, hf28, hf32, hf34, hf35, trivial⟩
theorem rc20 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 20) 20 :=
  UWordF.repW (rcG sg20 (by decide)) wr20
    ⟨hf1, hf2, hf3, hf5, hf13, hf14, hf15, hf17, hf25, hf26, hf27, hf29, trivial⟩
    ⟨hf6, hf8, hf9, hf10, hf18, hf20, hf21, hf22, hf30, hf32, hf33, hf34, trivial⟩
theorem rc21 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 21) 21 :=
  UWordF.repW (rcG sg21 (by decide)) wr21
    ⟨hf0, hf1, hf3, hf5, hf7, hf14, hf21, hf28, hf30, hf32, hf34, hf35, trivial⟩
    ⟨hf4, hf6, hf8, hf9, hf12, hf13, hf22, hf23, hf26, hf27, hf29, hf31, trivial⟩
theorem rc22 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 22) 22 :=
  UWordF.repW (rcG sg22 (by decide)) wr22
    ⟨hf1, hf2, hf5, hf7, hf11, hf15, hf20, hf24, hf28, hf30, hf33, hf34, trivial⟩
    ⟨hf8, hf9, hf10, hf12, hf16, hf17, hf18, hf19, hf23, hf25, hf26, hf27, trivial⟩
theorem rc23 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 23) 23 :=
  UWordF.repW (rcG sg23 (by decide)) wr23
    ⟨hf0, hf1, hf10, hf11, hf12, hf13, hf22, hf23, hf24, hf25, hf34, hf35, trivial⟩
    ⟨hf3, hf4, hf7, hf8, hf15, hf16, hf19, hf20, hf27, hf28, hf31, hf32, trivial⟩
theorem rc24 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 24) 24 :=
  UWordF.repW (rcG sg24 (by decide)) wr24
    ⟨hf1, hf2, hf9, hf10, hf13, hf14, hf21, hf22, hf25, hf26, hf33, hf34, trivial⟩
    ⟨hf3, hf5, hf6, hf8, hf15, hf17, hf18, hf20, hf27, hf29, hf30, hf32, trivial⟩
theorem rc25 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 25) 25 :=
  UWordF.repW (rcG sg25 (by decide)) wr25
    ⟨hf0, hf1, hf9, hf14, hf22, hf23, hf27, hf28, hf29, hf30, hf31, hf32, trivial⟩
    ⟨hf3, hf4, hf5, hf6, hf7, hf8, hf12, hf13, hf21, hf26, hf34, hf35, trivial⟩
theorem rc26 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 26) 26 :=
  UWordF.repW (rcG sg26 (by decide)) wr26
    ⟨hf1, hf2, hf9, hf10, hf17, hf19, hf20, hf23, hf24, hf27, hf28, hf30, trivial⟩
    ⟨hf5, hf7, hf8, hf11, hf12, hf15, hf16, hf18, hf25, hf26, hf33, hf34, trivial⟩
theorem rc27 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 27) 27 :=
  UWordF.repW (rcG sg27 (by decide)) wr27
    ⟨hf0, hf3, hf4, hf10, hf12, hf15, hf16, hf22, hf24, hf27, hf28, hf34, trivial⟩
    ⟨hf1, hf7, hf8, hf11, hf13, hf19, hf20, hf23, hf25, hf31, hf32, hf35, trivial⟩
theorem rc28 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 28) 28 :=
  UWordF.repW (rcG sg28 (by decide)) wr28
    ⟨hf2, hf3, hf6, hf10, hf14, hf15, hf18, hf22, hf26, hf27, hf30, hf34, trivial⟩
    ⟨hf1, hf5, hf8, hf9, hf13, hf17, hf20, hf21, hf25, hf29, hf32, hf33, trivial⟩
theorem rc29 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 29) 29 :=
  UWordF.repW (rcG sg29 (by decide)) wr29
    ⟨hf0, hf2, hf3, hf8, hf9, hf11, hf13, hf16, hf17, hf30, hf31, hf34, trivial⟩
    ⟨hf1, hf4, hf5, hf18, hf19, hf22, hf24, hf26, hf27, hf32, hf33, hf35, trivial⟩
theorem rc30 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 30) 30 :=
  UWordF.repW (rcG sg30 (by decide)) wr30
    ⟨hf3, hf7, hf9, hf10, hf11, hf12, hf13, hf14, hf16, hf20, hf29, hf30, trivial⟩
    ⟨hf5, hf6, hf15, hf19, hf21, hf22, hf23, hf24, hf25, hf26, hf28, hf32, trivial⟩
theorem rc31 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 31) 31 :=
  UWordF.repW (rcG sg31 (by decide)) wr31
    ⟨hf0, hf4, hf11, hf19, hf20, hf21, hf25, hf26, hf27, hf29, hf30, hf34, trivial⟩
    ⟨hf1, hf5, hf6, hf8, hf9, hf10, hf14, hf15, hf16, hf24, hf31, hf35, trivial⟩
theorem rc32 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 32) 32 :=
  UWordF.repW (rcG sg32 (by decide)) wr32
    ⟨hf2, hf11, hf12, hf13, hf18, hf19, hf21, hf27, hf28, hf29, hf32, hf34, trivial⟩
    ⟨hf1, hf3, hf6, hf7, hf8, hf14, hf16, hf17, hf22, hf23, hf24, hf33, trivial⟩
theorem rc33 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 33) 33 :=
  UWordF.repW (rcG sg33 (by decide)) wr33
    ⟨hf0, hf1, hf2, hf4, hf6, hf8, hf12, hf13, hf14, hf16, hf18, hf20, hf24, hf25, hf26, hf28, hf30, hf32, trivial⟩
    ⟨hf3, hf5, hf7, hf9, hf10, hf11, hf15, hf17, hf19, hf21, hf22, hf23, hf27, hf29, hf31, hf33, hf34, hf35,
      trivial⟩
theorem rc34 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 34) 34 :=
  UWordF.repW (rcG sg34 (by decide)) wr34
    ⟨hf0, hf2, hf5, hf7, hf8, hf10, hf12, hf14, hf17, hf19, hf20, hf22, hf24, hf26, hf29, hf31, hf32, hf34, trivial⟩
    ⟨hf1, hf3, hf4, hf6, hf9, hf11, hf13, hf15, hf16, hf18, hf21, hf23, hf25, hf27, hf28, hf30, hf33, hf35,
      trivial⟩
theorem rc35 : UWordF.RepC5 63 Pilot.LinT.t63 46650 1399991 Node.cap 175459 29 1045487 (Pilot.Q63.wr 35) 35 :=
  UWordF.repW (rcG sg35 (by decide)) wr35
    ⟨hf0, hf2, hf3, hf8, hf9, hf11, hf12, hf14, hf15, hf20, hf21, hf23, hf24, hf26, hf27, hf32, hf33, hf35, trivial⟩
    ⟨hf1, hf4, hf5, hf6, hf7, hf10, hf13, hf16, hf17, hf18, hf19, hf22, hf25, hf28, hf29, hf30, hf31, hf34,
      trivial⟩
theorem hFT63 : fT.val = packed 26 (3 * 791282)
    (PArr.winF (PArr.dT 63 139950 1000000001 Pilot.Q63.us) 526379 2900222 175459) :=
  fT.property.trans (UWordF.fineTU_of FU63 (by decide))
theorem fit63 : Fits 26 (3 * 791282) (PArr.winF (PArr.dT 63 139950 1000000001 Pilot.Q63.us) 526379 2900222 175459) :=
  UWordF.fitTU_of FU63 husq hlen63
end CutSound.UW63
end
end
section
namespace CutSound.LongQ35
open Density Rank Period
def ps : List ℕ := [2, 3, 13, 17, 29, 41]
set_option maxHeartbeats 0 in
theorem profile : Bounds 1576614 430080 7505772 7935852 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 41 1 (step 2 29 1 (step 2 17 1 (step 2 13 1 (step 2 3 1 (rank0 2))))))
theorem rbase : RankCorrect 2 1576614 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 35 LogShort.wheel (rho 35) ((42324544 : ℝ) / 262769) := by
  have t := base_of_bounds (q:=35) (by decide) (by decide) (by decide) profile
    (origins (e:=277754820) (z:=1171199) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=11) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 35 = 24 by decide] at z ⊢
  exact z
def rankq := (step 35 41 6 (step 35 37 18 (step 35 31 26 (step 35 29 29 (step 35 23 32 (step 35 19 24 (step 35 17 33 (step 35 13 27 (step 35 11 16 (step 35 3 12 (step 35 2 18 (rank0 35))))))))))))
theorem correct : RankCorrect 35 304250263527210 rankq := by
  have h0 := initial (q:=35) (by decide)
  have h1 := extend (p:=2) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=11) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 35 LogShort.wheel (rho 35) 1000000000 (endpointError 35 70099930567497600) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 35 225 := by
  refine ⟨(42324544 : ℝ) / 262769, endpointError 35 70099930567497600, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 35 = 24 by decide]
end CutSound.LongQ35
namespace CutSound.LongQ63
open Density Rank Period
def ps : List ℕ := [2, 5, 11, 17, 19, 37]
set_option maxHeartbeats 0 in
theorem profile : Bounds 1314610 414720 7110020 7524740 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 37 1 (step 2 19 1 (step 2 17 1 (step 2 11 1 (step 2 5 1 (rank0 2))))))
theorem rbase : RankCorrect 2 1314610 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=37) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 63 LogShort.wheel (rho 63) ((219035200 : ℝ) / 920227) := by
  have t := base_of_bounds (q:=63) (by decide) (by decide) (by decide) profile
    (origins (e:=616036500) (z:=479937) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=13) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 63 = 36 by decide] at z ⊢
  exact z
def rankq := (step 63 41 20 (step 63 37 46 (step 63 31 61 (step 63 29 50 (step 63 23 11 (step 63 19 10 (step 63 17 26 (step 63 13 34 (step 63 11 23 (step 63 5 38 (step 63 2 32 (rank0 63))))))))))))
theorem correct : RankCorrect 63 912750790581630 rankq := by
  have h0 := initial (q:=63) (by decide)
  have h1 := extend (p:=2) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=11) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 63 LogShort.wheel (rho 63) 1000000000 (endpointError 63 161375009625660600) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 63 333 := by
  refine ⟨(219035200 : ℝ) / 920227, endpointError 63 161375009625660600, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 63 = 36 by decide]
end CutSound.LongQ63
namespace CutSound.LongQ93
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 13, 17, 23]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3913910 1013760 28743000 29756760 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 23 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3913910 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 93 LogShort.wheel (rho 93) ((210461600 : ℝ) / 1103011) := by
  have t := base_of_bounds (q:=93) (by decide) (by decide) (by decide) profile
    (origins (e:=4340770500) (z:=1557147) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 93 = 60 by decide] at z ⊢
  exact z
def rankq := (step 93 41 59 (step 93 37 88 (step 93 29 77 (step 93 23 89 (step 93 19 49 (step 93 17 11 (step 93 13 43 (step 93 11 17 (step 93 7 40 (step 93 5 56 (step 93 2 47 (rank0 93))))))))))))
theorem correct : RankCorrect 93 304250263527210 rankq := by
  have h0 := initial (q:=93) (by decide)
  have h1 := extend (p:=2) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=89) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=88) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 93 LogShort.wheel (rho 93) 1000000000 (endpointError 93 362180183553619200) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 93 275 := by
  refine ⟨(210461600 : ℝ) / 1103011, endpointError 93 362180183553619200, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 93 = 60 by decide]
end CutSound.LongQ93
end
section
noncomputable section
namespace CutSound.ThrQ75
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨42100, 1163265, 96940, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q75_r42100
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th75.c P.N (Pilot.Th75.tlWf (Pilot.Th75.sg k)) (Pilot.Th75.thWf (Pilot.Th75.sg k))
    (gBase P (Pilot.Th75.sg k)) (Pilot.Th75.sA k) (Pilot.Th75.sB k) (Pilot.Th75.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th75.chk0
  · exact Pilot.Th75.chk1
  · exact Pilot.Th75.chk2
  · exact Pilot.Th75.chk3
  · exact Pilot.Th75.chk4
  · exact Pilot.Th75.chk5
  · exact Pilot.Th75.chk6
  · exact Pilot.Th75.chk7
  · exact Pilot.Th75.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q75_r42100 1264301 11021870177444 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th75.c.R (Pilot.Th75.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q75_r42100 (by norm_num) topOk
  show Edge.ideal 42100 1264301 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th75.c.R) 1 (Edge.unit Pilot.Th75.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th75.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th75.c.R) (n := 12) (s := Pilot.Th75.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th75.c.f = Node.fac 75 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 75 = 40 by decide]
  rfl
theorem o2 : O2q 75 P 343 Pilot.Th75.tlWf Pilot.Th75.thWf :=
  ThrGen.o2_gen 75 P Pilot.Th75.c 343 Pilot.Th75.tlWf Pilot.Th75.thWf 9 Pilot.Th75.sg Pilot.Th75.sA Pilot.Th75.sB Pilot.Th75.sp Pilot.Th75.pagesAll Pilot.Th75.s3 Pilot.Th75.jb Pilot.Th75.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th75.jbOk Pilot.Th75.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th75.sp)) chks
end CutSound.ThrQ75
end
end
section
noncomputable section
namespace CutSound.ThrQ81
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨33400, 922876, 76907, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q81_r33400
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th81.c P.N (Pilot.Th81.tlWf (Pilot.Th81.sg k)) (Pilot.Th81.thWf (Pilot.Th81.sg k))
    (gBase P (Pilot.Th81.sg k)) (Pilot.Th81.sA k) (Pilot.Th81.sB k) (Pilot.Th81.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th81.chk0
  · exact Pilot.Th81.chk1
  · exact Pilot.Th81.chk2
  · exact Pilot.Th81.chk3
  · exact Pilot.Th81.chk4
  · exact Pilot.Th81.chk5
  · exact Pilot.Th81.chk6
  · exact Pilot.Th81.chk7
  · exact Pilot.Th81.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q81_r33400 1003879 11304901232846 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th81.c.R (Pilot.Th81.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q81_r33400 (by norm_num) topOk
  show Edge.ideal 33400 1003879 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th81.c.R) 1 (Edge.unit Pilot.Th81.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th81.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th81.c.R) (n := 12) (s := Pilot.Th81.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th81.c.f = Node.fac 81 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 81 = 54 by decide]
  rfl
theorem o2 : O2q 81 P 461 Pilot.Th81.tlWf Pilot.Th81.thWf :=
  ThrGen.o2_gen 81 P Pilot.Th81.c 461 Pilot.Th81.tlWf Pilot.Th81.thWf 9 Pilot.Th81.sg Pilot.Th81.sA Pilot.Th81.sB Pilot.Th81.sp Pilot.Th81.pagesAll Pilot.Th81.s3 Pilot.Th81.jb Pilot.Th81.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th81.jbOk Pilot.Th81.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th81.sp)) chks
end CutSound.ThrQ81
end
end
