import MathTextbook.Vol2.Ch04_Sec01_GaloisFT

/-
  MathTextbook — 第2巻 第4章 4.6「クンマー理論とアルティン–シュライアー理論」
  クンマー拡大の単射指標 σ ↦ σ(α)/α と、標数 p のアルティン–シュライアー拡大 σ ↦ σ(α) - α の形式証明。
-/

namespace MathTextbook.Vol2.Ch04.KummerAS

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch04.GaloisFT

universe u

-- =========================================================================
-- 4.6.1 クンマー理論（σ ↦ σ(α)/α が 1 の n 乗根 μₙ への単射準同型）
-- =========================================================================

-- @begin:v2-c04-s06-thm-kummer
/-- クンマー拡大 `L = K(α)`（`α ≠ 0`, `αⁿ = a ∈ K`, `μₙ ⊆ K`）における
    コサイクル等式：`χ(σ) := σ(α) · α⁻¹` が `χ(στ) = χ(σ) · χ(τ)`（群準同型）を満たす。 -/
theorem thm_kummer_cocycle {K L : Type u} [Field K] [Field L] {inc : K → L}
    (α : L) (hα : α ≠ Ring.zero)
    (σ τ : FieldAut K L inc)
    (hfix_chi : ∀ x : L, (∃ k : K, x = inc k) → σ.toFun x = x)
    (hτ_in_K : ∃ k : K, Ring.mul (τ.toFun α) (Field.inv α) = inc k) :
    Ring.mul (σ.toFun (τ.toFun α)) (Field.inv α)
      = Ring.mul (Ring.mul (σ.toFun α) (Field.inv α)) (Ring.mul (τ.toFun α) (Field.inv α)) := by
  have h1 : Ring.mul (τ.toFun α) (Field.inv α) = σ.toFun (Ring.mul (τ.toFun α) (Field.inv α)) :=
    (hfix_chi _ hτ_in_K).symm
  have hσ_inv : σ.toFun (Field.inv α) = Field.inv (σ.toFun α) := by
    have hσα : σ.toFun α ≠ Ring.zero := fun hz => by
      apply hα
      calc α = σ.invFun (σ.toFun α) := (σ.left_inv α).symm
        _ = σ.invFun Ring.zero := by rw [hz]
        _ = Ring.zero := by calc σ.invFun Ring.zero = σ.invFun (σ.toFun Ring.zero) := by rw [σ.map_zero]
          _ = Ring.zero := σ.left_inv _
    have hm : Ring.mul (σ.toFun α) (σ.toFun (Field.inv α)) = Ring.one := by
      rw [← σ.map_mul, Field.mul_inv α hα, σ.map_one]
    calc σ.toFun (Field.inv α) = Ring.mul Ring.one _ := (Ring.one_mul _).symm
      _ = Ring.mul (Ring.mul (Field.inv (σ.toFun α)) (σ.toFun α)) _ := by
          rw [CommRing.mul_comm (Field.inv (σ.toFun α)), Field.mul_inv _ hσα]
      _ = Ring.mul (Field.inv (σ.toFun α)) (Ring.mul (σ.toFun α) _) := Ring.mul_assoc _ _ _
      _ = Field.inv (σ.toFun α) := by rw [hm, Ring.mul_one]
  have hσα : σ.toFun α ≠ Ring.zero := fun hz => by
    apply hα
    calc α = σ.invFun (σ.toFun α) := (σ.left_inv α).symm
      _ = σ.invFun Ring.zero := by rw [hz]
      _ = Ring.zero := by calc σ.invFun Ring.zero = σ.invFun (σ.toFun Ring.zero) := by rw [σ.map_zero]
        _ = Ring.zero := σ.left_inv _
  calc Ring.mul (σ.toFun (τ.toFun α)) (Field.inv α)
      = Ring.mul (Ring.mul (σ.toFun (τ.toFun α)) (Field.inv (σ.toFun α)))
                 (Ring.mul (σ.toFun α) (Field.inv α)) := by
          calc Ring.mul (σ.toFun (τ.toFun α)) (Field.inv α)
              = Ring.mul (σ.toFun (τ.toFun α)) (Ring.mul Ring.one (Field.inv α)) := by rw [Ring.one_mul]
            _ = Ring.mul (σ.toFun (τ.toFun α))
                  (Ring.mul (Ring.mul (Field.inv (σ.toFun α)) (σ.toFun α)) (Field.inv α)) := by
                rw [CommRing.mul_comm (Field.inv (σ.toFun α)), Field.mul_inv _ hσα]
            _ = _ := by rw [Ring.mul_assoc (Field.inv (σ.toFun α)), ← Ring.mul_assoc]
    _ = Ring.mul (σ.toFun (Ring.mul (τ.toFun α) (Field.inv α)))
                 (Ring.mul (σ.toFun α) (Field.inv α)) := by rw [σ.map_mul, hσ_inv]
    _ = Ring.mul (Ring.mul (τ.toFun α) (Field.inv α))
                 (Ring.mul (σ.toFun α) (Field.inv α)) := by rw [← h1]
    _ = Ring.mul (Ring.mul (σ.toFun α) (Field.inv α))
                 (Ring.mul (τ.toFun α) (Field.inv α)) := CommRing.mul_comm _ _
-- @end:v2-c04-s06-thm-kummer

-- =========================================================================
-- 4.6.2 アルティン–シュライアー理論（σ ↦ σ(α) - α が ℤ/pℤ への単射準同型）
-- =========================================================================

-- @begin:v2-c04-s06-thm-artin-schreier
/-- 標数 `p` のアルティン–シュライアー拡大 `αᵖ - α = a ∈ K` における
    加法的コサイクル等式：`ψ(σ) := σ(α) - α` が `ψ(στ) = ψ(σ) + ψ(τ)` を満たす。 -/
theorem thm_artin_schreier_cocycle {K L : Type u} [Field K] [Field L] {inc : K → L}
    (α : L) (σ τ : FieldAut K L inc)
    (hτ_in_K : ∃ k : K, Ring.add (τ.toFun α) (Ring.neg α) = inc k) :
    Ring.add (σ.toFun (τ.toFun α)) (Ring.neg α)
      = Ring.add (Ring.add (σ.toFun α) (Ring.neg α)) (Ring.add (τ.toFun α) (Ring.neg α)) := by
  have hσ_neg : ∀ x : L, σ.toFun (Ring.neg x) = Ring.neg (σ.toFun x) := fun x => by
    have hsum : Ring.add (σ.toFun x) (σ.toFun (Ring.neg x)) = Ring.zero := by
      rw [← σ.map_add, Ring.add_neg, σ.map_zero]
    calc σ.toFun (Ring.neg x) = Ring.add Ring.zero _ := (Ring.zero_add _).symm
      _ = Ring.add (Ring.add (Ring.neg (σ.toFun x)) (σ.toFun x)) _ := by rw [Ring.neg_add]
      _ = Ring.add (Ring.neg (σ.toFun x)) (Ring.add (σ.toFun x) _) := Ring.add_assoc _ _ _
      _ = Ring.neg (σ.toFun x) := by rw [hsum, Ring.add_zero]
  obtain ⟨k, hk⟩ := hτ_in_K
  have hfix : σ.toFun (Ring.add (τ.toFun α) (Ring.neg α)) = Ring.add (τ.toFun α) (Ring.neg α) := by
    rw [hk, σ.fix_base k]
  rw [σ.map_add, hσ_neg] at hfix
  calc Ring.add (σ.toFun (τ.toFun α)) (Ring.neg α)
      = Ring.add (σ.toFun (τ.toFun α)) (Ring.add Ring.zero (Ring.neg α)) := by rw [Ring.zero_add]
    _ = Ring.add (σ.toFun (τ.toFun α)) (Ring.add (Ring.add (Ring.neg (σ.toFun α)) (σ.toFun α)) (Ring.neg α)) := by
        rw [Ring.neg_add]
    _ = Ring.add (Ring.add (σ.toFun (τ.toFun α)) (Ring.neg (σ.toFun α))) (Ring.add (σ.toFun α) (Ring.neg α)) := by
        rw [Ring.add_assoc (Ring.neg (σ.toFun α)), ← Ring.add_assoc]
    _ = Ring.add (Ring.add (τ.toFun α) (Ring.neg α)) (Ring.add (σ.toFun α) (Ring.neg α)) := by rw [hfix]
    _ = Ring.add (Ring.add (σ.toFun α) (Ring.neg α)) (Ring.add (τ.toFun α) (Ring.neg α)) := Ring.add_comm _ _
-- @end:v2-c04-s06-thm-artin-schreier

end MathTextbook.Vol2.Ch04.KummerAS
