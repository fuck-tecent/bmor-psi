import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchG0ReplayAll

-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Lucchini.Result


theorem refutation : ¬ Kourovka.K20_49.kourovka_20_49 :=
  G0ChecksPlan.refute_of_blocks G0Replay.normal_all G0Replay.relation_all
    G0Replay.fourth_all G0Replay.norm_all

end Lucchini.Result
