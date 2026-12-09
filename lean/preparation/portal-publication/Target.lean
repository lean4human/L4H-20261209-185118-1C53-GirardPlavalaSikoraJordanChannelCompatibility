import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

abbrev JordanChannelCompatibility.Mat (ι : Type*) := Matrix ι ι ℂ

open JordanChannelCompatibility

abbrev JordanChannelCompatibility.Map (ι κ : Type*) := Mat ι →ₗ[ℂ] Mat κ

/-- The linear map given by a finite Kraus family. -/
noncomputable def JordanChannelCompatibility.ofKraus {A B R κ : Type*} [Fintype A]
    [Star R] [CommSemiring R] [Fintype κ] (K : κ → Matrix B A R) :
    Matrix A A R →ₗ[R] Matrix B B R :=
  ∑ k : κ, {
    toFun X := K k * X * (K k).conjTranspose
    map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' r x := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  }

/-- In finite dimensions, complete positivity and trace preservation have this Kraus form. -/
def JordanChannelCompatibility.IsChannel {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : Mat A → Mat B) : Prop :=
  ∃ r : ℕ, ∃ K : Fin r → Matrix B A ℂ,
    (∑ k, (K k).conjTranspose * K k) = 1 ∧ ∀ ρ, T ρ = ofKraus K ρ

/-- Tensor two maps in the matrix-unit bases and regroup the two row and column indices. -/
noncomputable def JordanChannelCompatibility.tensorMap {A B C D R : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq C]
    [CommSemiring R] (M₁ : Matrix A A R →ₗ[R] Matrix B B R)
    (M₂ : Matrix C C R →ₗ[R] Matrix D D R) :
    Matrix (A × C) (A × C) R →ₗ[R] Matrix (B × D) (B × D) R :=
  let h := LinearMap.toMatrix
    (Module.Basis.tensorProduct (Matrix.stdBasis R A A) (Matrix.stdBasis R C C))
    (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D))
    (TensorProduct.map M₁ M₂)
  let row := Equiv.prodProdProdComm B B D D
  let col := Equiv.prodProdProdComm A A C C
  let entries := Matrix.reindex row col h
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C))
    (Matrix.stdBasis R (B × D) (B × D)) entries

noncomputable def JordanChannelCompatibility.partialTraceLeft {A B : Type*} [Fintype A]
    (joint : Mat (A × B)) : Mat B :=
  fun b d => ∑ a, joint (a, b) (a, d)

noncomputable def JordanChannelCompatibility.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Mat (A × B)) : Mat A :=
  fun a c => ∑ b, joint (a, b) (c, b)

noncomputable def JordanChannelCompatibility.traceX1 {d : ℕ}
    (A : Mat (Fin d × (Fin d × Fin d))) :
    Mat (Fin d × Fin d) :=
  fun p q => ∑ r : Fin d, A (p.1, (r, p.2)) (q.1, (r, q.2))

noncomputable def JordanChannelCompatibility.traceX2 {d : ℕ}
    (A : Mat (Fin d × (Fin d × Fin d))) :
    Mat (Fin d × Fin d) :=
  fun p q => ∑ r : Fin d, A (p.1, (p.2, r)) (q.1, (q.2, r))

/-- The unnormalized Choi matrix of the identity channel. -/
noncomputable def JordanChannelCompatibility.identityChoi (d : ℕ) : Mat (Fin d × Fin d) :=
  fun (j₁, i₁) (j₂, i₂) =>
    (LinearMap.id : Map (Fin d) (Fin d)) (Matrix.single i₁ i₂ 1) j₁ j₂

noncomputable def JordanChannelCompatibility.jordanAction {d : ℕ}
    (Φ Ψ : Map (Fin d) (Fin d)) (A : Mat (Fin d × (Fin d × Fin d))) :
    Mat (Fin d × (Fin d × Fin d)) :=
  tensorMap (LinearMap.id : Map (Fin d) (Fin d)) (tensorMap Φ Ψ) A

def JordanChannelCompatibility.Compatible {d : ℕ} (Φ Ψ : Map (Fin d) (Fin d)) : Prop :=
  ∃ Γ : Map (Fin d) (Fin d × Fin d), IsChannel (⇑Γ) ∧
    (∀ R, partialTraceRight (Γ R) = Φ R) ∧ (∀ R, partialTraceLeft (Γ R) = Ψ R)

def JordanChannelCompatibility.JordanCompatible {d : ℕ}
    (Φ Ψ : Map (Fin d) (Fin d)) : Prop :=
  ∃ A : Mat (Fin d × (Fin d × Fin d)), A.IsHermitian ∧
    traceX1 A = identityChoi d ∧ traceX2 A = identityChoi d ∧ (jordanAction Φ Ψ A).PosSemidef

/-- Girard, Plávala and Sikora's conjecture on channels with a common dimension. -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (Φ Ψ : Map (Fin d) (Fin d)),
    IsChannel (⇑Φ) → IsChannel (⇑Ψ) → Compatible Φ Ψ → JordanCompatible Φ Ψ
