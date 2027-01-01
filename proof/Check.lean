import Proof728
import Proof

/-!
The official statements, copied by script from google-deepmind/formal-conjectures (Apache-2.0,
Copyright 2025-2026 The Formal Conjectures Authors), and closed with the theorems of this project.
-/

section
open Real
open scoped Nat Topology
namespace Official728

theorem erdos_728 :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ C > (0 : ℝ), ∀ C' > C,
      ∃ a b n : ℕ,
        0 < n ∧
        ε * n < a ∧
        ε * n < b ∧
        a ! * b ! ∣ n ! * (a + b - n)! ∧
        a + b > n + C * log n ∧
        a + b < n + C' * log n :=
  Erdos728.erdos_728

end Official728
end

section
open Real
open scoped Nat Topology
namespace Official728b

theorem erdos_728 :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ C > (0 : ℝ), ∀ C' > C,
      ∃ a b n : ℕ,
        0 < n ∧
        ε * n < a ∧
        ε * n < b ∧
        a ! * b ! ∣ n ! * (a + b - n)! ∧
        a + b > n + C * log n ∧
        a + b < n + C' * log n :=
  ErdosFactorial.erdos_728

end Official728b
end

section
namespace Official729

theorem erdos_729 :
    ∀ (C : ℝ) (hC : C > 0),
      ∃ K ≥ 3, Set.Infinite { T : ℕ × ℕ × ℕ |
        let (a, b, n) := T
        a > 0 ∧ b > 0 ∧ n > 0 ∧
        (a : ℝ) + b > n + C * Real.log n ∧
        ∀ p, p.Prime → p > K →
          padicValNat p ((n.factorial / (a.factorial * b.factorial) : ℚ).den) = 0 } :=
  ErdosFactorial.erdos_729

end Official729
end

section
open Filter
namespace Official401

theorem erdos_401 :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      ∀ (r : ℕ) (hr : 1 ≤ r),
        {n : ℕ | ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧
          (a₁ : ℝ) + a₂ > n + f r * Real.log n ∧
          a₁.factorial * a₂.factorial ∣
            n.factorial * (∏ i ∈ Finset.range r, Nat.nth Nat.Prime i) ^ n}.Infinite :=
  ErdosFactorial.erdos_401

end Official401
end

#print axioms Official728.erdos_728
#print axioms Official728b.erdos_728
#print axioms Official729.erdos_729
#print axioms Official401.erdos_401
