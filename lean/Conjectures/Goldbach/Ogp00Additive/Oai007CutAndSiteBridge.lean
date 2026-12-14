import Conjectures.Goldbach.Ogp00Additive.HarvestGlue
import Conjectures.Erdos.EpsOai007TruncatedSiteWeight
import Conjectures.Erdos.EpsOai007DeletedEnvelope

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Community.Oai007CutAndSiteBridge with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Community

noncomputable section

theorem proved_oai007_truncated_site_weight : CommunityOAI007TruncatedSiteWeightStmt :=
  Conjectures.Erdos.EpsOai007TruncatedSiteWeight

theorem proved_oai007_deleted_envelope : CommunityOAI007DeletedEnvelopeStmt :=
  Conjectures.Erdos.EpsOai007DeletedEnvelope

theorem oai007Input_of_wordwiseTrace
    (hTrace : CommunityOAI007WordwiseTraceStmt) :
    OpenAI007WordwiseTraceAndCutInput :=
  oai007Input_of_community hTrace proved_oai007_deleted_envelope proved_oai007_truncated_site_weight

end
end AllScalesEPSElliott.Community
