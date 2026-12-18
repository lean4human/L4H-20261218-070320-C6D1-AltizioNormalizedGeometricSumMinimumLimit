-- trureturing-ref: 458ba9b37ba1f61cc96b5d54e14fec77bbe6179c
import Target
import AltizioLower
import D5.S3.Zeros.AltizioStrongDiskBound

theorem wishpool_solution : wishpool_target_prop :=
  AltizioLimit.exact_of_uniform_bound D5.S3.Zeros.AltizioStrongDiskBound.result
