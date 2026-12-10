import Mathlib

open Classical
open scoped BigOperators Kronecker ComplexOrder

abbrev vdggBehavior (s o : ℕ) := Fin s → Fin s → Fin o → Fin o → NNReal
abbrev vdggSettingLaw (s : ℕ) := stdSimplex NNReal (Fin s × Fin s)
abbrev vdggLocalModel (s o : ℕ) :=
  stdSimplex NNReal ((Fin s → Fin o) × (Fin s → Fin o))

noncomputable def vdggRelativeEntropy {α : Type*} [Fintype α]
    (q p : α → NNReal) : EReal :=
  if ∀ z, p z = 0 → q z = 0 then
    ((∑ z, (q z : ℝ) * Real.log ((q z : ℝ) / (p z : ℝ)) / Real.log 2 : ℝ) : EReal)
  else ⊤

noncomputable def vdggLocalBehavior {s o : ℕ}
    (μ : vdggLocalModel s o) : vdggBehavior s o := fun x y a b =>
  ∑ t, if t.1 x = a ∧ t.2 y = b then μ t else 0

noncomputable def vdggProductLaw {s : ℕ}
    (α β : stdSimplex NNReal (Fin s)) : vdggSettingLaw s :=
  ⟨fun xy => α xy.1 * β xy.2, (by intro xy; positivity), by
    calc
      (∑ xy : Fin s × Fin s, α.val xy.1 * β.val xy.2) =
          ∑ x, α.val x * ∑ y, β.val y := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
      _ = 1 := by rw [β.property.2]; simpa using α.property.2⟩

noncomputable def vdggJoint {s o : ℕ}
    (σ : vdggSettingLaw s) (q : vdggBehavior s o) :
    (Fin s × Fin s) × (Fin o × Fin o) → NNReal := fun z =>
  σ z.1 * q z.1.1 z.1.2 z.2.1 z.2.2

noncomputable def vdggStrengthAt {s o : ℕ}
    (q : vdggBehavior s o) (σ : vdggSettingLaw s) : EReal :=
  ⨅ μ : vdggLocalModel s o,
    vdggRelativeEntropy (vdggJoint σ q) (vdggJoint σ (vdggLocalBehavior μ))

noncomputable def vdggStrength {s o : ℕ} (q : vdggBehavior s o) : EReal :=
  ⨆ α : stdSimplex NNReal (Fin s), ⨆ β : stdSimplex NNReal (Fin s),
    vdggStrengthAt q (vdggProductLaw α β)

abbrev vdggTwoQubitIndex := Fin 2 × Fin 2
abbrev vdggTwoQubitOperator := Matrix vdggTwoQubitIndex vdggTwoQubitIndex ℂ

noncomputable def vdggSingletCoefficient (a b : Fin 2) : ℂ :=
  if a = 0 ∧ b = 1 then (Real.sqrt 2 : ℂ)⁻¹
  else if a = 1 ∧ b = 0 then -(Real.sqrt 2 : ℂ)⁻¹ else 0

noncomputable def vdggTwoSinglets : vdggTwoQubitIndex × vdggTwoQubitIndex → ℂ := fun z =>
  vdggSingletCoefficient z.1.1 z.2.1 * vdggSingletCoefficient z.1.2 z.2.2

def vdggIsPVM (P : Fin 4 → vdggTwoQubitOperator) : Prop :=
  (∀ a, P a ≠ 0 ∧ star (P a) = P a ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧ ∑ a, P a = 1

structure VdggExperiment where
  alice : Fin 4 → Fin 4 → vdggTwoQubitOperator
  bob : Fin 4 → Fin 4 → vdggTwoQubitOperator

def vdggValid (e : VdggExperiment) : Prop :=
  (∀ x, vdggIsPVM (e.alice x)) ∧ ∀ y, vdggIsPVM (e.bob y)

def vdggProductOperator (P : vdggTwoQubitOperator) : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, P = A ⊗ₖ B

def vdggJointMeasurement (e : VdggExperiment) : Prop :=
  (∃ x a, ¬ vdggProductOperator (e.alice x a)) ∨
    ∃ y b, ¬ vdggProductOperator (e.bob y b)

noncomputable def vdggBorn (e : VdggExperiment) (x y a b : Fin 4) : ℂ :=
  dotProduct (star vdggTwoSinglets) ((e.alice x a ⊗ₖ e.bob y b).mulVec vdggTwoSinglets)

noncomputable def vdggQuantum (e : VdggExperiment) : vdggBehavior 4 4 := fun x y a b =>
  Real.toNNReal (vdggBorn e x y a b).re

noncomputable def vdggPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def vdggPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

noncomputable def vdggChshAlice (x a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (if a = 0 then 1 else -1 : ℂ) •
    (if x = 0 then vdggPauliZ else vdggPauliX))

noncomputable def vdggChshBob (y b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (if b = 0 then 1 else -1 : ℂ) •
    (-(Real.sqrt 2 : ℂ)⁻¹ •
      (if y = 0 then vdggPauliZ + vdggPauliX else vdggPauliZ - vdggPauliX)))

noncomputable def vdggChshBorn (x y a b : Fin 2) : ℂ :=
  let ψ := fun z : Fin 2 × Fin 2 => vdggSingletCoefficient z.1 z.2
  dotProduct (star ψ) ((vdggChshAlice x a ⊗ₖ vdggChshBob y b).mulVec ψ)

noncomputable def vdggChsh : vdggBehavior 2 2 := fun x y a b =>
  Real.toNNReal (vdggChshBorn x y a b).re

def wishpool_target_prop : Prop :=
  ∃ e : VdggExperiment, vdggValid e ∧ vdggJointMeasurement e ∧
    vdggStrength (vdggQuantum e) > 2 * vdggStrength vdggChsh
