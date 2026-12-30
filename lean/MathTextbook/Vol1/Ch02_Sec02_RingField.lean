import MathTextbook.Vol1.Ch02_Sec01_GroupDef

/-
  MathTextbook — 第1巻 第2章 2.2「環・体の定義」
  環の基本性質・単元群・体が整域であることの形式証明。
-/

namespace MathTextbook.Vol1.Ch02.RingSec

universe u

/-- 単位元つき環（必ずしも可換でない）。 -/
class Ring (R : Type u) where
  add : R → R → R
  zero : R
  neg : R → R
  mul : R → R → R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- 可換環。 -/
class CommRing (R : Type u) extends Ring R where
  mul_comm : ∀ a b, mul a b = mul b a

/-- 整域（零環でなく零因子を持たない可換環）。 -/
class IntegralDomain (R : Type u) extends CommRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

/-- 体（零環でない可換環で、非零元がすべて乗法逆元を持つもの）。 -/
class Field (K : Type u) extends CommRing K where
  one_ne_zero : one ≠ zero
  inv : K → K
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- 環の加法に関する群構造（補題用）。 -/
@[instance_reducible]
def addGroup (R : Type u) [Ring R] : Group R where
  mul := Ring.add
  one := Ring.zero
  inv := Ring.neg
  mul_assoc := Ring.add_assoc
  one_mul := Ring.zero_add
  mul_one := Ring.add_zero
  inv_mul := Ring.neg_add
  mul_inv := Ring.add_neg

-- =========================================================================
-- 2.2.1 環の基本性質（零元との積と符号規則）
-- =========================================================================

-- @begin:v1-c02-s02-prop-ring-zero-neg
theorem prop_ring_mul_zero {R : Type u} [Ring R] (a : R) :
    Ring.mul a Ring.zero = Ring.zero := by
  have h : Ring.add (Ring.mul a Ring.zero) (Ring.mul a Ring.zero)
      = Ring.add (Ring.mul a Ring.zero) Ring.zero := by
    calc
      Ring.add (Ring.mul a Ring.zero) (Ring.mul a Ring.zero)
          = Ring.mul a (Ring.add Ring.zero Ring.zero) := (Ring.left_distrib a Ring.zero Ring.zero).symm
      _ = Ring.mul a Ring.zero := by rw [Ring.zero_add]
      _ = Ring.add (Ring.mul a Ring.zero) Ring.zero := (Ring.add_zero _).symm
  exact @prop_mul_left_cancel R (addGroup R) _ _ _ h

theorem prop_ring_zero_mul {R : Type u} [Ring R] (a : R) :
    Ring.mul Ring.zero a = Ring.zero := by
  have h : Ring.add (Ring.mul Ring.zero a) (Ring.mul Ring.zero a)
      = Ring.add (Ring.mul Ring.zero a) Ring.zero := by
    calc
      Ring.add (Ring.mul Ring.zero a) (Ring.mul Ring.zero a)
          = Ring.mul (Ring.add Ring.zero Ring.zero) a := (Ring.right_distrib Ring.zero Ring.zero a).symm
      _ = Ring.mul Ring.zero a := by rw [Ring.zero_add]
      _ = Ring.add (Ring.mul Ring.zero a) Ring.zero := (Ring.add_zero _).symm
  exact @prop_mul_left_cancel R (addGroup R) _ _ _ h

theorem prop_ring_neg_mul {R : Type u} [Ring R] (a b : R) :
    Ring.mul (Ring.neg a) b = Ring.neg (Ring.mul a b) := by
  apply @prop_inv_unique R (addGroup R) (Ring.mul a b) (Ring.mul (Ring.neg a) b)
  calc
    Ring.add (Ring.mul a b) (Ring.mul (Ring.neg a) b)
        = Ring.mul (Ring.add a (Ring.neg a)) b := (Ring.right_distrib a (Ring.neg a) b).symm
    _ = Ring.mul Ring.zero b := by rw [Ring.add_neg]
    _ = Ring.zero := prop_ring_zero_mul b

theorem prop_ring_mul_neg {R : Type u} [Ring R] (a b : R) :
    Ring.mul a (Ring.neg b) = Ring.neg (Ring.mul a b) := by
  apply @prop_inv_unique R (addGroup R) (Ring.mul a b) (Ring.mul a (Ring.neg b))
  calc
    Ring.add (Ring.mul a b) (Ring.mul a (Ring.neg b))
        = Ring.mul a (Ring.add b (Ring.neg b)) := (Ring.left_distrib a b (Ring.neg b)).symm
    _ = Ring.mul a Ring.zero := by rw [Ring.add_neg]
    _ = Ring.zero := prop_ring_mul_zero a

theorem prop_ring_neg_mul_neg {R : Type u} [Ring R] (a b : R) :
    Ring.mul (Ring.neg a) (Ring.neg b) = Ring.mul a b := by
  calc
    Ring.mul (Ring.neg a) (Ring.neg b)
        = Ring.neg (Ring.mul a (Ring.neg b)) := prop_ring_neg_mul a (Ring.neg b)
    _ = Ring.neg (Ring.neg (Ring.mul a b)) := by rw [prop_ring_mul_neg]
    _ = Ring.mul a b := @prop_inv_inv R (addGroup R) (Ring.mul a b)
-- @end:v1-c02-s02-prop-ring-zero-neg

-- =========================================================================
-- 2.2.2 単元群 Rˣ
-- =========================================================================

/-- 環 `R` の可逆元（単元）の型 `Rˣ`。 -/
def Units (R : Type u) [Ring R] : Type u :=
  { u : R // ∃ v : R, Ring.mul u v = Ring.one ∧ Ring.mul v u = Ring.one }

-- @begin:v1-c02-s02-prop-unit-group
@[instance_reducible]
noncomputable def unitsGroup (R : Type u) [Ring R] : Group (Units R) where
  mul x y :=
    ⟨Ring.mul x.val y.val, by
      obtain ⟨vx, hxv, hvx⟩ := x.property
      obtain ⟨vy, hyv, hvy⟩ := y.property
      refine ⟨Ring.mul vy vx, ?_, ?_⟩
      · calc
          Ring.mul (Ring.mul x.val y.val) (Ring.mul vy vx)
              = Ring.mul x.val (Ring.mul (Ring.mul y.val vy) vx) := by
                rw [Ring.mul_assoc, ← Ring.mul_assoc y.val vy vx]
          _ = Ring.mul x.val (Ring.mul Ring.one vx) := by rw [hyv]
          _ = Ring.mul x.val vx := by rw [Ring.one_mul]
          _ = Ring.one := hxv
      · calc
          Ring.mul (Ring.mul vy vx) (Ring.mul x.val y.val)
              = Ring.mul vy (Ring.mul (Ring.mul vx x.val) y.val) := by
                rw [Ring.mul_assoc, ← Ring.mul_assoc vx x.val y.val]
          _ = Ring.mul vy (Ring.mul Ring.one y.val) := by rw [hvx]
          _ = Ring.mul vy y.val := by rw [Ring.one_mul]
          _ = Ring.one := hvy⟩
  one := ⟨Ring.one, ⟨Ring.one, Ring.one_mul _, Ring.one_mul _⟩⟩
  inv x :=
    ⟨Classical.choose x.property,
      ⟨x.val, (Classical.choose_spec x.property).2, (Classical.choose_spec x.property).1⟩⟩
  mul_assoc a b c := Subtype.ext (Ring.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (Ring.one_mul a.val)
  mul_one a := Subtype.ext (Ring.mul_one a.val)
  inv_mul a := Subtype.ext (Classical.choose_spec a.property).2
  mul_inv a := Subtype.ext (Classical.choose_spec a.property).1
-- @end:v1-c02-s02-prop-unit-group

-- =========================================================================
-- 2.2.3 体は整域である
-- =========================================================================

-- @begin:v1-c02-s02-prop-field-is-domain
@[instance_reducible]
def prop_field_to_domain (K : Type u) [Field K] : IntegralDomain K where
  one_ne_zero := Field.one_ne_zero
  mul_eq_zero := by
    intro a b hab
    cases Classical.em (a = Ring.zero) with
    | inl ha => exact Or.inl ha
    | inr ha =>
      right
      calc
        b = Ring.mul Ring.one b := (Ring.one_mul b).symm
        _ = Ring.mul (Ring.mul (Field.inv a) a) b := by
          rw [CommRing.mul_comm (Field.inv a) a, Field.mul_inv a ha]
        _ = Ring.mul (Field.inv a) (Ring.mul a b) := Ring.mul_assoc _ _ _
        _ = Ring.mul (Field.inv a) Ring.zero := by rw [hab]
        _ = Ring.zero := prop_ring_mul_zero _
-- @end:v1-c02-s02-prop-field-is-domain

end MathTextbook.Vol1.Ch02.RingSec
