import OMAStatements.S_mo_232534
import Mathlib

open OMA.S_mo_232534

private lemma compatible {n r : ℕ} (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
    (γ γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ) :
    IsAnchorCompatible ρ γ γ' (pathBundleMorphism a) t ↔ IsAPathAt ρ γ γ' a t := by
  constructor
  · intro h
    have he : pathBundleMorphism a t 1 = a t := by funext i; simp [pathBundleMorphism]
    simpa [he, IsAPathAt] using h 1
  · intro h v
    unfold IsAPathAt at h
    rw [← h]
    funext i
    simp only [anchorEval, pathBundleMorphism, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem OMA.solution : type_of% @OMA.S_mo_232534.main := by
  refine ⟨?_, fun _ _ => compatible, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · intro a
      constructor <;> intro t x y <;> funext i <;> simp [pathBundleMorphism, add_mul, mul_assoc]
    · intro a t
      funext i
      simp [pathBundleMorphism]
    · intro Φ h
      funext t v
      simpa [pathBundleMorphism] using! (h.2 t v 1).symm
  · intro n r ρ γ γ' a t h
    constructor
    · constructor
      · intro ha f df hf
        rw [show anchorEval ρ (γ t) (a t) = γ' from ha]
        exact hf.comp_hasDerivAt t h
      · intro hc
        funext i
        let π : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
        exact (hc π π π.hasFDerivAt).unique (π.hasFDerivAt.comp_hasDerivAt t h)
    · intro m hm η hη v
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨1, by omega⟩
      let u := fun k => pathBundleMorphism a t (v k)
      change η u = 0
      by_cases hzero : v j = 0
      · have h₀ := hη.1 u j 0
        rw [show (fun α => 0 * u j α) = u j by funext k; simp [u, pathBundleMorphism, hzero],
          Function.update_eq_self, zero_mul] at h₀
        exact h₀
      · let w := Function.update u i (u j)
        have hw : η w = 0 := hη.2 w i j (by simp [i,j]) (by simp [w,i,j])
        have hw' : (fun α => v i / v j * w i α) = u i := by
          funext α
          simp only [w, Function.update_self, u, pathBundleMorphism]
          field_simp
        have h₁ := hη.1 w i (v i / v j)
        rw [hw', hw, mul_zero, show Function.update w i (u i) = u by simp [w]] at h₁
        exact h₁
  · intro r C hC f g f' g' a a' t hf hg ha α
    refine ⟨hg.mul (ha α), hf.mul (ha α), ?_⟩
    let T := fun i j => f t * a t i * (g t * a t j) * C α i j
    have hsum : (∑ i, ∑ j, T i j) = -(∑ i, ∑ j, T i j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold T
      rw [hC α i j]
      ring
    have hzero : (∑ i, ∑ j, T i j) = 0 := by linarith
    rw [hzero]
    simp only [pathBundleMorphism]
    ring
  · constructor
    · intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [so3Bracket]
    intro R ω t γ γ' a
    have h : IsAPathAt so3Anchor (γ t) γ' a t := by
      funext i
      fin_cases i <;> simp [anchorEval, so3Anchor, γ, γ', a, Fin.sum_univ_succ] <;> ring
    refine ⟨?_, h, (compatible _ _ _ _ _).mpr h⟩
    apply hasDerivAt_pi.mpr
    intro i
    have hω : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    fin_cases i
    · simpa [γ, γ', mul_assoc, mul_comm, mul_left_comm] using hω.cos.const_mul R
    · simpa [γ, γ', mul_assoc, mul_comm, mul_left_comm] using hω.sin.const_mul R
    · simpa [γ, γ'] using hasDerivAt_const t (0 : ℝ)
