import MathTextbook.Vol1.Ch02_Sec04_Order

/-
  MathTextbook — 第1巻 第2章 2.5「準同型と同型」
  群準同型の基本性質・核と像の部分群性・同型の逆写像と合成の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u v w

/-- 群準同型写像 `φ : G → H`。 -/
structure GroupHom (G : Type u) (H : Type v) [Group G] [Group H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (a * b) = toFun a * toFun b

theorem GroupHom.ext {G : Type u} {H : Type v} [Group G] [Group H]
    {φ ψ : GroupHom G H} (h : ∀ x : G, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  have hf := funext h
  subst hf
  rfl

/-- 群準同型の合成。 -/
def GroupHom.comp {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]
    (ψ : GroupHom H K) (φ : GroupHom G H) : GroupHom G K where
  toFun x := ψ.toFun (φ.toFun x)
  map_mul a b := by rw [φ.map_mul, ψ.map_mul]

/-- 恒等群準同型。 -/
def GroupHom.id (G : Type u) [Group G] : GroupHom G G where
  toFun x := x
  map_mul _ _ := rfl

/-- 群同型（全単射な群準同型が存在すること）。 -/
def IsGroupIso {G : Type u} {H : Type v} [Group G] [Group H] (φ : GroupHom G H) : Prop :=
  Bijective φ.toFun

-- =========================================================================
-- 2.5.1 単位元・逆元・冪の保存
-- =========================================================================

-- @begin:v1-c02-s05-prop-hom-unit-inv
theorem prop_hom_map_one {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) : φ.toFun e = e := by
  have h : φ.toFun e * φ.toFun e = φ.toFun e * e := by
    rw [← φ.map_mul, one_gmul, gmul_one]
  exact prop_mul_left_cancel h

theorem prop_hom_map_inv {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) (a : G) : φ.toFun a⁻¹ = (φ.toFun a)⁻¹ := by
  apply prop_inv_unique
  rw [← φ.map_mul, gmul_inv, prop_hom_map_one]

theorem prop_hom_map_npow {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) (a : G) (n : Nat) :
    φ.toFun (npow a n) = npow (φ.toFun a) n := by
  induction n with
  | zero => exact prop_hom_map_one φ
  | succ k ih =>
    change φ.toFun (npow a k * a) = npow (φ.toFun a) k * φ.toFun a
    rw [φ.map_mul, ih]
-- @end:v1-c02-s05-prop-hom-unit-inv

-- =========================================================================
-- 2.5.2 核と像・単射性の判定
-- =========================================================================

-- @begin:v1-c02-s05-prop-ker-im-subgroup
def GroupHom.ker {G : Type u} {H : Type v} [Group G] [Group H] (φ : GroupHom G H) : Subgroup G where
  carrier x := φ.toFun x = e
  one_mem := prop_hom_map_one φ
  mul_mem ha hb := by
    show φ.toFun _ = e
    rw [φ.map_mul, ha, hb, one_gmul]
  inv_mem ha := by
    show φ.toFun _ = e
    rw [prop_hom_map_inv, ha, prop_inv_one]

def GroupHom.im {G : Type u} {H : Type v} [Group G] [Group H] (φ : GroupHom G H) : Subgroup H where
  carrier y := ∃ x : G, φ.toFun x = y
  one_mem := ⟨e, prop_hom_map_one φ⟩
  mul_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, φ.map_mul a b⟩
  inv_mem := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, prop_hom_map_inv φ a⟩

theorem prop_hom_injective_iff_ker_trivial {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) :
    Injective φ.toFun ↔ ∀ x : G, φ.ker.carrier x → x = e := by
  constructor
  · intro hinj x hx
    apply hinj
    exact hx.trans (prop_hom_map_one φ).symm
  · intro hker x y hxy
    have h1 : φ.ker.carrier (x⁻¹ * y) := by
      show φ.toFun (x⁻¹ * y) = e
      rw [φ.map_mul, prop_hom_map_inv, hxy, inv_gmul]
    have h2 : x⁻¹ * y = e := hker (x⁻¹ * y) h1
    calc
      x = x * e := (gmul_one x).symm
      _ = x * (x⁻¹ * y) := by rw [h2]
      _ = (x * x⁻¹) * y := (gmul_assoc x x⁻¹ y).symm
      _ = e * y := by rw [gmul_inv]
      _ = y := one_gmul y
-- @end:v1-c02-s05-prop-ker-im-subgroup

-- =========================================================================
-- 2.5.3 群同型の合成と逆同型
-- =========================================================================

-- @begin:v1-c02-s05-prop-iso-inv-comp
theorem prop_iso_comp {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]
    {φ : GroupHom G H} {ψ : GroupHom H K}
    (hφ : IsGroupIso φ) (hψ : IsGroupIso ψ) : IsGroupIso (ψ.comp φ) :=
  @thm_bijective_comp G H K φ.toFun ψ.toFun hφ hψ

theorem prop_iso_exists_inv_hom {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) (hiso : IsGroupIso φ) :
    ∃ ψ : GroupHom H G, IsGroupIso ψ ∧
      (∀ x : G, ψ.toFun (φ.toFun x) = x) ∧ (∀ y : H, φ.toFun (ψ.toFun y) = y) := by
  obtain ⟨g, hleft, hright⟩ := (thm_bijective_iff_exists_inverse φ.toFun).mp hiso
  let ψ : GroupHom H G :=
    { toFun := g
      map_mul := fun y₁ y₂ => by
        apply hiso.1
        rw [hright (y₁ * y₂), φ.map_mul, hright y₁, hright y₂] }
  refine ⟨ψ, ?_, hleft, hright⟩
  exact (thm_bijective_iff_exists_inverse ψ.toFun).mpr ⟨φ.toFun, hright, hleft⟩
-- @end:v1-c02-s05-prop-iso-inv-comp

end MathTextbook.Vol1.Ch02
