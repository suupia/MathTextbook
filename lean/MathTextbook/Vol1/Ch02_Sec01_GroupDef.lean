import MathTextbook.Vol1.Ch01_Sec01_SetsLogic

/-
  MathTextbook — 第1巻 第2章 2.1「群の定義」
  Mathlib なしの素の Lean 4 による群の公理・一意性・逆元規則・左公理の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

universe u

/-- 群の公理を満たす型クラス。 -/
class Group (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

instance {G : Type u} [Group G] : Mul G := ⟨Group.mul⟩

/-- 群 `G` の単位元。 -/
abbrev e {G : Type u} [Group G] : G := Group.one

/-- 群 `G` の逆元記法 `a⁻¹`。 -/
postfix:max "⁻¹" => Group.inv

theorem gmul_assoc {G : Type u} [Group G] (a b c : G) :
    (a * b) * c = a * (b * c) := Group.mul_assoc a b c

theorem one_gmul {G : Type u} [Group G] (a : G) :
    e * a = a := Group.one_mul a

theorem gmul_one {G : Type u} [Group G] (a : G) :
    a * e = a := Group.mul_one a

theorem inv_gmul {G : Type u} [Group G] (a : G) :
    a⁻¹ * a = e := Group.inv_mul a

theorem gmul_inv {G : Type u} [Group G] (a : G) :
    a * a⁻¹ = e := Group.mul_inv a

-- =========================================================================
-- 2.1.1 単位元・逆元の一意性と簡約律
-- =========================================================================

-- @begin:v1-c02-s01-prop-unit-inv-unique
theorem prop_one_unique {G : Type u} [Group G] {e' : G}
    (h : ∀ a : G, e' * a = a) : e' = e := by
  calc
    e' = e' * e := (gmul_one e').symm
    _ = e := h e

theorem prop_inv_unique {G : Type u} [Group G] {a b : G}
    (h : a * b = e) : b = a⁻¹ := by
  calc
    b = e * b := (one_gmul b).symm
    _ = (a⁻¹ * a) * b := by rw [inv_gmul]
    _ = a⁻¹ * (a * b) := gmul_assoc a⁻¹ a b
    _ = a⁻¹ * e := by rw [h]
    _ = a⁻¹ := gmul_one a⁻¹

theorem prop_mul_left_cancel {G : Type u} [Group G] {a b c : G}
    (h : a * b = a * c) : b = c := by
  calc
    b = e * b := (one_gmul b).symm
    _ = (a⁻¹ * a) * b := by rw [inv_gmul]
    _ = a⁻¹ * (a * b) := gmul_assoc a⁻¹ a b
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = (a⁻¹ * a) * c := (gmul_assoc a⁻¹ a c).symm
    _ = e * c := by rw [inv_gmul]
    _ = c := one_gmul c

theorem prop_mul_right_cancel {G : Type u} [Group G] {a b c : G}
    (h : b * a = c * a) : b = c := by
  calc
    b = b * e := (gmul_one b).symm
    _ = b * (a * a⁻¹) := by rw [gmul_inv]
    _ = (b * a) * a⁻¹ := (gmul_assoc b a a⁻¹).symm
    _ = (c * a) * a⁻¹ := by rw [h]
    _ = c * (a * a⁻¹) := gmul_assoc c a a⁻¹
    _ = c * e := by rw [gmul_inv]
    _ = c := gmul_one c
-- @end:v1-c02-s01-prop-unit-inv-unique

-- =========================================================================
-- 2.1.2 逆元の計算規則
-- =========================================================================

-- @begin:v1-c02-s01-prop-inv-rules
theorem prop_inv_inv {G : Type u} [Group G] (a : G) : (a⁻¹)⁻¹ = a :=
  (prop_inv_unique (inv_gmul a)).symm

theorem prop_inv_mul_rev {G : Type u} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  symm
  apply prop_inv_unique
  calc
    (a * b) * (b⁻¹ * a⁻¹) = a * (b * (b⁻¹ * a⁻¹)) := gmul_assoc a b (b⁻¹ * a⁻¹)
    _ = a * ((b * b⁻¹) * a⁻¹) := by rw [← gmul_assoc b b⁻¹ a⁻¹]
    _ = a * (e * a⁻¹) := by rw [gmul_inv]
    _ = a * a⁻¹ := by rw [one_gmul]
    _ = e := gmul_inv a

theorem prop_inv_one {G : Type u} [Group G] : (e : G)⁻¹ = e :=
  (prop_inv_unique (gmul_one (e : G))).symm
-- @end:v1-c02-s01-prop-inv-rules

-- =========================================================================
-- 2.1.3 左公理からの群の構成
-- =========================================================================

-- @begin:v1-c02-s01-prop-left-axioms
theorem prop_group_of_left_axioms {G : Type u}
    (mul : G → G → G) (one : G) (inv : G → G)
    (hassoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c))
    (hone_mul : ∀ a : G, mul one a = a)
    (hinv_mul : ∀ a : G, mul (inv a) a = one) :
    (∀ a : G, mul a (inv a) = one) ∧ (∀ a : G, mul a one = a) := by
  have hmul_inv : ∀ a : G, mul a (inv a) = one := by
    intro a
    calc
      mul a (inv a)
          = mul one (mul a (inv a)) := (hone_mul _).symm
      _ = mul (mul (inv (inv a)) (inv a)) (mul a (inv a)) := by rw [hinv_mul (inv a)]
      _ = mul (inv (inv a)) (mul (inv a) (mul a (inv a))) := hassoc _ _ _
      _ = mul (inv (inv a)) (mul (mul (inv a) a) (inv a)) := by rw [← hassoc (inv a) a (inv a)]
      _ = mul (inv (inv a)) (mul one (inv a)) := by rw [hinv_mul a]
      _ = mul (inv (inv a)) (inv a) := by rw [hone_mul]
      _ = one := hinv_mul (inv a)
  refine ⟨hmul_inv, ?_⟩
  intro a
  calc
    mul a one = mul a (mul (inv a) a) := by rw [hinv_mul a]
    _ = mul (mul a (inv a)) a := (hassoc a (inv a) a).symm
    _ = mul one a := by rw [hmul_inv a]
    _ = a := hone_mul a
-- @end:v1-c02-s01-prop-left-axioms

end MathTextbook.Vol1.Ch02
