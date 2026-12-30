import MathTextbook.Vol1.Ch02_Sec06_CosetsLagrange

/-
  MathTextbook — 第1巻 第2章 2.7「両側剰余類」
  両側剰余類の類別と HxK 内の左 K 剰余類の個数（軌道の大きさ）の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u

/-- 両側剰余類 `HxK = { y ∈ G | ∃ h ∈ H, ∃ k ∈ K, y = h * x * k }`。 -/
def DoubleCoset {G : Type u} [Group G] (H K : Subgroup G) (x : G) : Set G :=
  fun y => ∃ h : G, H.carrier h ∧ ∃ k : G, K.carrier k ∧ y = h * x * k

/-- 両側剰余類を定める同値関係。 -/
def doubleCosetSetoid {G : Type u} [Group G] (H K : Subgroup G) : Setoid G where
  r x y := DoubleCoset H K x y
  iseqv :=
    { refl := fun x => ⟨e, H.one_mem, e, K.one_mem, by rw [one_gmul, gmul_one]⟩
      symm := fun {x y} ⟨h, hh, k, hk, hy⟩ =>
        ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by
          rw [hy]
          calc
            x = e * x * e := by rw [one_gmul, gmul_one]
            _ = (h⁻¹ * h) * x * (k * k⁻¹) := by rw [inv_gmul, gmul_inv]
            _ = h⁻¹ * ((h * x) * k) * k⁻¹ := by
              simp only [gmul_assoc]⟩
      trans := fun {x y z} ⟨h₁, hh₁, k₁, hk₁, hy⟩ ⟨h₂, hh₂, k₂, hk₂, hz⟩ =>
        ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, k₁ * k₂, K.mul_mem hk₁ hk₂, by
          rw [hz, hy]
          calc
            (h₂ * (h₁ * x * k₁)) * k₂
                = (h₂ * (h₁ * x)) * (k₁ * k₂) := by
                  simp only [gmul_assoc]
            _ = ((h₂ * h₁) * x) * (k₁ * k₂) := by simp only [gmul_assoc]⟩ }

-- =========================================================================
-- 2.7.1 両側剰余類による類別
-- =========================================================================

-- @begin:v1-c02-s07-prop-double-coset-equiv
theorem prop_double_coset_equiv_class {G : Type u} [Group G] (H K : Subgroup G) (x : G) :
    EquivClass (doubleCosetSetoid H K) x = DoubleCoset H K x := rfl

theorem prop_double_coset_disjoint_or_eq {G : Type u} [Group G] (H K : Subgroup G) (x y : G) :
    (∃ z, DoubleCoset H K x z ∧ DoubleCoset H K y z) → DoubleCoset H K x = DoubleCoset H K y :=
  prop_equiv_class_disjoint_or_eq (doubleCosetSetoid H K) x y
-- @end:v1-c02-s07-prop-double-coset-equiv

-- =========================================================================
-- 2.7.2 両側剰余類 HxK 内の左 K 剰余類の分解
-- =========================================================================

/-- `H` の部分群 `H ∩ xKx⁻¹`（`H` 上の作用の安定化群）。 -/
def stabSubgroup {G : Type u} [Group G] (H K : Subgroup G) (x : G) : Subgroup H.Elem where
  carrier h := K.carrier (x⁻¹ * h.val * x)
  one_mem := by
    show K.carrier (x⁻¹ * e * x)
    rw [gmul_one, inv_gmul]
    exact K.one_mem
  mul_mem := fun {a b} ha hb => by
    show K.carrier (x⁻¹ * (a.val * b.val) * x)
    have heq : x⁻¹ * (a.val * b.val) * x = (x⁻¹ * a.val * x) * (x⁻¹ * b.val * x) := by
      calc
        x⁻¹ * (a.val * b.val) * x
            = x⁻¹ * (a.val * (e * b.val)) * x := by rw [one_gmul]
        _ = x⁻¹ * (a.val * ((x * x⁻¹) * b.val)) * x := by rw [gmul_inv]
        _ = (x⁻¹ * a.val * x) * (x⁻¹ * b.val * x) := by
          simp only [gmul_assoc]
    rw [heq]
    exact K.mul_mem ha hb
  inv_mem := fun {a} ha => by
    show K.carrier (x⁻¹ * a.val⁻¹ * x)
    have heq : x⁻¹ * a.val⁻¹ * x = (x⁻¹ * a.val * x)⁻¹ := by
      rw [prop_inv_mul_rev, prop_inv_mul_rev, prop_inv_inv]
      simp only [gmul_assoc]
    rw [heq]
    exact K.inv_mem ha

-- @begin:v1-c02-s07-prop-double-coset-decomp
theorem prop_double_coset_left_cosets_equipotent {G : Type u} [Group G]
    (H K : Subgroup G) (x : G) :
    Equipotent
      (Quotient (leftCosetSetoid (stabSubgroup H K x)))
      { q : Quotient (leftCosetSetoid K) // ∃ h : H.Elem, q = Quotient.mk (leftCosetSetoid K) (h.val * x) } := by
  let s := leftCosetSetoid (stabSubgroup H K x)
  let raw : H.Elem → { q : Quotient (leftCosetSetoid K) // ∃ h : H.Elem, q = Quotient.mk (leftCosetSetoid K) (h.val * x) } :=
    fun h => ⟨Quotient.mk (leftCosetSetoid K) (h.val * x), ⟨h, rfl⟩⟩
  let f : Quotient s → { q : Quotient (leftCosetSetoid K) // ∃ h : H.Elem, q = Quotient.mk (leftCosetSetoid K) (h.val * x) } :=
    Quotient.lift raw fun h₁ h₂ hrel => by
      apply Subtype.ext
      apply Quotient.sound
      show K.carrier ((h₁.val * x)⁻¹ * (h₂.val * x))
      have heq : (h₁.val * x)⁻¹ * (h₂.val * x) = x⁻¹ * (h₁.val⁻¹ * h₂.val) * x := by
        rw [prop_inv_mul_rev]
        simp only [gmul_assoc]
      rw [heq]
      exact hrel
  refine ⟨f, ?_, ?_⟩
  · -- 単射性
    intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ heq
    intro h₁ h₂ hsub
    have hq : Quotient.mk (leftCosetSetoid K) (h₁.val * x) =
        Quotient.mk (leftCosetSetoid K) (h₂.val * x) := congrArg Subtype.val hsub
    have hK : K.carrier ((h₁.val * x)⁻¹ * (h₂.val * x)) := Quotient.exact hq
    apply Quotient.sound
    show K.carrier (x⁻¹ * (h₁.val⁻¹ * h₂.val) * x)
    have heq' : x⁻¹ * (h₁.val⁻¹ * h₂.val) * x = (h₁.val * x)⁻¹ * (h₂.val * x) := by
      rw [prop_inv_mul_rev]
      simp only [gmul_assoc]
    rw [heq']
    exact hK
  · -- 全射性
    rintro ⟨q, h, rfl⟩
    exact ⟨Quotient.mk s h, rfl⟩
-- @end:v1-c02-s07-prop-double-coset-decomp

end MathTextbook.Vol1.Ch02
