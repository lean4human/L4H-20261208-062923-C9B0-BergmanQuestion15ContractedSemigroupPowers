import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Span

open scoped IsMulCommutative

/-- The vector space with basis the nonzero elements of the semigroup. -/
abbrev BergmanQuestion15Contracted (F S : Type*) [Zero F] [Zero S] :=
  {s : S // s ≠ 0} →₀ F

/-- The absorbing zero of the semigroup maps to the zero vector. -/
noncomputable def bergmanQuestion15Delta (F S : Type*) [Field F] [Zero S]
    (s : S) : BergmanQuestion15Contracted F S := by
  classical
  exact if h : s = 0 then 0 else Finsupp.single ⟨s, h⟩ 1

/-- The basis products are the contracted images of semigroup products. -/
noncomputable def bergmanQuestion15Product (F S : Type*) [Field F] [Zero S] [Mul S] :
    BergmanQuestion15Contracted F S →ₗ[F]
      BergmanQuestion15Contracted F S →ₗ[F] BergmanQuestion15Contracted F S :=
  Finsupp.llift (S := F) (R := F) (X := {s : S // s ≠ 0})
    (M := BergmanQuestion15Contracted F S →ₗ[F] BergmanQuestion15Contracted F S) (fun s =>
      Finsupp.llift (S := F) (R := F) (X := {s : S // s ≠ 0})
        (M := BergmanQuestion15Contracted F S) (fun t =>
          bergmanQuestion15Delta F S (s.val * t.val)))

noncomputable instance bergmanQuestion15Mul (F S : Type*) [Field F] [Zero S] [Mul S] :
    Mul (BergmanQuestion15Contracted F S) :=
  ⟨fun f g => bergmanQuestion15Product F S f g⟩

/-- The natural index `k` denotes a product of `k + 1` copies of `a`. -/
def bergmanQuestion15PositivePower {A : Type*} [Mul A] (a : A) : ℕ → A
  | 0 => a
  | k + 1 => bergmanQuestion15PositivePower a k * a

/-- The affirmative proposition asked in Bergman's Question 15. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type) [SemigroupWithZero S] [IsMulCommutative S]
    (F : Type) [Field F] [CharZero F] (X : Set S), X.Finite →
    ∀ k : ℕ,
      Set.InjOn (fun s => bergmanQuestion15PositivePower s k) X →
      (∀ s ∈ X, s ≠ 0 → bergmanQuestion15PositivePower s k ≠ 0) →
      ∀ w ∈ Submodule.span F (bergmanQuestion15Delta F S '' X),
        w ≠ 0 → bergmanQuestion15PositivePower w k ≠ 0
