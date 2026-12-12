-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.QuantumBounds.StatisticalStrengthMagicSquare

open D5.S3.QuantumBounds.StatisticalStrengthMagicSquare in
theorem wishpool_solution : wishpool_target_prop := by
  have solved := result
  unfold claim at solved
  obtain ⟨experiment, valid, jointMeasurement, bound⟩ := solved
  refine ⟨⟨experiment.alice, experiment.bob⟩, valid, jointMeasurement, ?_⟩
  change (2 : EReal) * S chsh < S (quantum experiment)
  have chshStrengthLe : S chsh ≤ S_cor chsh := by
    unfold S S_cor
    exact iSup_le fun α => iSup_le fun β =>
      le_iSup (strengthAt chsh) (productLaw α β)
  have uniformStrengthLe : S_uni (quantum experiment) ≤ S (quantum experiment) := by
    unfold S_uni uniformLaw S
    exact le_iSup_of_le (uniform 4)
      (le_iSup (fun β => strengthAt (quantum experiment) (productLaw (uniform 4) β))
        (uniform 4))
  calc
    (2 : EReal) * S chsh ≤ 2 * S_cor chsh :=
      mul_le_mul_of_nonneg_left chshStrengthLe (by norm_num)
    _ < S_uni (quantum experiment) := bound
    _ ≤ S (quantum experiment) := uniformStrengthLe
