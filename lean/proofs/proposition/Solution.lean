-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Combinatorics.SpectralGraph.PetrTurekWreathEigenvaluesRefutation

open D5.S3.Combinatorics.SpectralGraph.PetrTurekWreathEigenvaluesRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply result
  unfold claim
  intro n k hk hnk hcoprime
  simpa only [PetrTurekWreath.eigenvalue, if_pos hcoprime,
    PetrTurekWreath.coprimeValue, PetrTurekWreath.lambdaOne, lam, lambdaOne] using h n k hk hnk
