-- trureturing-ref: 6a75e45ffa17e072af804ba14016546336421869
import Target
import D5.S0.Certificates.Algebra.BergmanQuestion15Refutation

open D5.S0.Certificates.Algebra.BergmanQuestion15Refutation

private theorem bergmanQuestion15PositivePower_eq {A : Type*} [Mul A] (a : A) (k : ℕ) :
    bergmanQuestion15PositivePower a k = positivePower a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bergmanQuestion15PositivePower, positivePower, ih]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro affirm
  apply result
  intro S _ _ F _ _ X finite k injective nonzero w inSpan wNonzero
  have delta_eq : bergmanQuestion15Delta F S = delta F S := rfl
  have h := affirm S F X finite k
  simp only [bergmanQuestion15PositivePower_eq, delta_eq] at h
  exact h injective nonzero w inSpan wNonzero
