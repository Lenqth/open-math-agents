import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H3
-- Credit: @Lenqth

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1

/-- The residual factor `23` has a unique supplier among `U`. -/
def H1 : Prop :=
  ∀ (a : ℕ) (U : Finset ℕ),
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ≠ 23 ∧ p ≠ 43 ∧ p ≠ 31 ∧
      p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ U, (p + 1)) =
      2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ p ∈ U, p) →
    ∃! q : ℕ, q ∈ U ∧ 23 ∣ q + 1

/-- A prime supplying both residual factors `11` and `23` is necessarily large. -/
def H2 : Prop :=
  ∀ (a : ℕ) (U : Finset ℕ) (q : ℕ),
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ≠ 23 ∧ p ≠ 43 ∧ p ≠ 31 ∧
      p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ U, (p + 1)) =
      2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ p ∈ U, p) →
    q ∈ U → 11 ∣ q + 1 → 23 ∣ q + 1 → 12143 ≤ q

/-- The remaining exponent bound after recording both supplier constraints. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16 ≤ a →
    (∀ d ∈ ((({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37,
        38, 39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76,
        77, 80, 82, 83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122,
        123, 124, 131, 133, 134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ) ∪
        ({2, 4, 16} : Finset ℕ)) ∪
        ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181,
          200, 213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305,
          309, 311, 327, 329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ)),
      a % (2 * d) ≠ d) →
    (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ≠ 23 ∧ p ≠ 43 ∧ p ≠ 31 ∧
      p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    ¬ 11 ∣ 2 ^ a + 1 →
    (2 ^ a + 1) * 2 ^ 20 * (∏ p ∈ U, (p + 1)) =
      2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ p ∈ U, p) →
    (∃! q : ℕ, q ∈ U ∧ 11 ∣ q + 1) →
    (∃! q : ℕ, q ∈ U ∧ 23 ∣ q + 1) →
    (∀ q ∈ U, 11 ∣ q + 1 → 23 ∣ q + 1 → 12143 ≤ q) →
    a ≤ M

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H3 := by
  rintro h23 hcommon ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro a U ha hsieve hU hseed hbalance h11
  have h23' := h23 a U hU hbalance
  have hcommon' : ∀ q ∈ U, 11 ∣ q + 1 → 23 ∣ q + 1 → 12143 ≤ q :=
    fun q hq hq11 hq23 => hcommon a U q hU hbalance hq hq11 hq23
  exact hM a U ha hsieve hU hseed hbalance h11 h23' hcommon'

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1
