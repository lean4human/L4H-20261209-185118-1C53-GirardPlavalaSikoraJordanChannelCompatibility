-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.QuantumChannels.JordanCompatibilityRefutation

open scoped ComplexOrder MatrixOrder

set_option maxRecDepth 4096 in
open D5.S3.QuantumChannels.JordanCompatibilityRefutation in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  refine result ?_
  intro d Φ Ψ hΦ hΨ hCompatible
  cases d with
  | zero =>
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · change (0 : Mat (Fin 0 × (Fin 0 × Fin 0))).conjTranspose = 0
      exact Matrix.ext fun p _ => Fin.elim0 p.1
    · exact Matrix.ext fun p _ => Fin.elim0 p.1
    · exact Matrix.ext fun p _ => Fin.elim0 p.1
    · simpa only [jordanAction, map_zero] using
        (Matrix.PosSemidef.zero : (0 : Mat (Fin 0 × (Fin 0 × Fin 0))).PosSemidef)
  | succ d =>
    have hΦTarget : JordanChannelCompatibility.IsChannel (⇑Φ) := hΦ
    have hΨTarget : JordanChannelCompatibility.IsChannel (⇑Ψ) := hΨ
    have hCompatibleTarget : JordanChannelCompatibility.Compatible Φ Ψ := hCompatible
    have hJordanTarget : JordanChannelCompatibility.JordanCompatible Φ Ψ :=
      h (Nat.succ d) (Nat.succ_pos d) Φ Ψ hΦTarget hΨTarget hCompatibleTarget
    exact hJordanTarget
