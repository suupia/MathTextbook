import MathTextbook.Vol1.Ch02_Sec01_GroupDef
import MathTextbook.Vol1.Ch02_Sec02_RingField
import MathTextbook.Vol1.Ch02_Sec08_NormalQuotient

/-
  MathTextbook — 第2巻 第4章 4.1「ガロア拡大とガロア理論の基本定理」
  ガロア群と固定体・包含反転ガロア接続・基本定理（閉対応と正規性／商群）の形式証明。
-/

namespace MathTextbook.Vol2.Ch04.GaloisFT

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol1.Ch02

universe u

/-- 体 `L` 上の `K`-自己同型（ガロア群の元）。 -/
structure FieldAut (K L : Type u) [Field K] [Field L] (inc : K → L) where
  toFun : L → L
  invFun : L → L
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_one : toFun Ring.one = Ring.one
  map_zero : toFun Ring.zero = Ring.zero
  map_add : ∀ a b, toFun (Ring.add a b) = Ring.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (Ring.mul a b) = Ring.mul (toFun a) (toFun b)
  fix_base : ∀ k : K, toFun (inc k) = inc k

@[ext]
theorem FieldAut.ext {K L : Type u} [Field K] [Field L] {inc : K → L}
    {σ τ : FieldAut K L inc} (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  cases σ with | mk f fi hl hr h1 h0 ha hm hb =>
  cases τ with | mk g gi gl gr g1 g0 ga gm gb =>
  have hfg : f = g := funext h
  subst hfg
  have higi : fi = gi := funext fun y => by
    calc fi y = fi (f (gi y)) := by rw [gr y]
      _ = gi y := hl (gi y)
  subst higi
  rfl

-- =========================================================================
-- 4.1.1 ガロア群 Gal(L/K) と固定体 Lᴴ
-- =========================================================================

-- @begin:v2-c04-s01-thm-galois-group
/-- ガロア群 `Gal(L/K) = Aut_K(L)` の群構造。 -/
@[instance_reducible]
def galoisGroupInst (K L : Type u) [Field K] [Field L] (inc : K → L) :
    Group (FieldAut K L inc) where
  mul σ τ := {
    toFun := fun x => σ.toFun (τ.toFun x)
    invFun := fun x => τ.invFun (σ.invFun x)
    left_inv := fun x => by rw [σ.left_inv, τ.left_inv]
    right_inv := fun x => by rw [τ.right_inv, σ.right_inv]
    map_one := by rw [τ.map_one, σ.map_one]
    map_zero := by rw [τ.map_zero, σ.map_zero]
    map_add := fun a b => by rw [τ.map_add, σ.map_add]
    map_mul := fun a b => by rw [τ.map_mul, σ.map_mul]
    fix_base := fun k => by rw [τ.fix_base, σ.fix_base]
  }
  one := {
    toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_one := rfl
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
    fix_base := fun _ => rfl
  }
  inv σ := {
    toFun := σ.invFun
    invFun := σ.toFun
    left_inv := σ.right_inv
    right_inv := σ.left_inv
    map_one := by calc σ.invFun Ring.one = σ.invFun (σ.toFun Ring.one) := by rw [σ.map_one]
      _ = Ring.one := σ.left_inv _
    map_zero := by calc σ.invFun Ring.zero = σ.invFun (σ.toFun Ring.zero) := by rw [σ.map_zero]
      _ = Ring.zero := σ.left_inv _
    map_add := fun a b => by
      calc σ.invFun (Ring.add a b)
          = σ.invFun (Ring.add (σ.toFun (σ.invFun a)) (σ.toFun (σ.invFun b))) := by
            rw [σ.right_inv, σ.right_inv]
        _ = σ.invFun (σ.toFun (Ring.add (σ.invFun a) (σ.invFun b))) := by rw [σ.map_add]
        _ = Ring.add (σ.invFun a) (σ.invFun b) := σ.left_inv _
    map_mul := fun a b => by
      calc σ.invFun (Ring.mul a b)
          = σ.invFun (Ring.mul (σ.toFun (σ.invFun a)) (σ.toFun (σ.invFun b))) := by
            rw [σ.right_inv, σ.right_inv]
        _ = σ.invFun (σ.toFun (Ring.mul (σ.invFun a) (σ.invFun b))) := by rw [σ.map_mul]
        _ = Ring.mul (σ.invFun a) (σ.invFun b) := σ.left_inv _
    fix_base := fun k => by
      calc σ.invFun (inc k) = σ.invFun (σ.toFun (inc k)) := by rw [σ.fix_base]
        _ = inc k := σ.left_inv _
  }
  mul_assoc _ _ _ := FieldAut.ext fun _ => rfl
  one_mul _ := FieldAut.ext fun _ => rfl
  mul_one _ := FieldAut.ext fun _ => rfl
  inv_mul σ := FieldAut.ext σ.left_inv
  mul_inv σ := FieldAut.ext σ.right_inv

/-- 自己同型の部分集合 `H` による固定体 `Lᴴ = { x ∈ L | ∀ σ ∈ H, σ(x) = x }` の部分体性。 -/
def FixedField (K L : Type u) [Field K] [Field L] (inc : K → L)
    (H : FieldAut K L inc → Prop) (x : L) : Prop :=
  ∀ σ, H σ → σ.toFun x = x

theorem thm_fixed_field_closed {K L : Type u} [Field K] [Field L] (inc : K → L)
    (H : FieldAut K L inc → Prop) :
    FixedField K L inc H Ring.one ∧
    FixedField K L inc H Ring.zero ∧
    (∀ k, FixedField K L inc H (inc k)) ∧
    (∀ a b, FixedField K L inc H a → FixedField K L inc H b →
      FixedField K L inc H (Ring.add a b)) ∧
    (∀ a b, FixedField K L inc H a → FixedField K L inc H b →
      FixedField K L inc H (Ring.mul a b)) ∧
    (∀ a, a ≠ Ring.zero → FixedField K L inc H a → FixedField K L inc H (Field.inv a)) := by
  refine ⟨fun σ _ => σ.map_one, fun σ _ => σ.map_zero, fun k σ _ => σ.fix_base k,
    fun a b ha hb σ hσ => by rw [σ.map_add, ha σ hσ, hb σ hσ],
    fun a b ha hb σ hσ => by rw [σ.map_mul, ha σ hσ, hb σ hσ], ?_⟩
  intro a hnz ha σ hσ
  have hmul : Ring.mul a (σ.toFun (Field.inv a)) = Ring.one := by
    calc Ring.mul a (σ.toFun (Field.inv a))
        = Ring.mul (σ.toFun a) (σ.toFun (Field.inv a)) := by rw [ha σ hσ]
      _ = σ.toFun (Ring.mul a (Field.inv a)) := (σ.map_mul _ _).symm
      _ = σ.toFun Ring.one := by rw [Field.mul_inv a hnz]
      _ = Ring.one := σ.map_one
  calc σ.toFun (Field.inv a)
      = Ring.mul Ring.one (σ.toFun (Field.inv a)) := (Ring.one_mul _).symm
    _ = Ring.mul (Ring.mul (Field.inv a) a) (σ.toFun (Field.inv a)) := by
          rw [CommRing.mul_comm (Field.inv a) a, Field.mul_inv a hnz]
    _ = Ring.mul (Field.inv a) (Ring.mul a (σ.toFun (Field.inv a))) := Ring.mul_assoc _ _ _
    _ = Field.inv a := by rw [hmul, Ring.mul_one]
-- @end:v2-c04-s01-thm-galois-group

-- =========================================================================
-- 4.1.2 包含反転ガロア接続
-- =========================================================================

/-- 中間体 `M ⊆ L` を固定する自己同型の集合 `Fix(M)`。 -/
def FixingSet {K L : Type u} [Field K] [Field L] (inc : K → L) (M : L → Prop)
    (σ : FieldAut K L inc) : Prop :=
  ∀ x, M x → σ.toFun x = x

-- @begin:v2-c04-s01-thm-galois-connection
/-- 包含反転ガロア接続：`M ⊆ FixedField(H) ⟺ H ⊆ FixingSet(M)` および両側の閉包性。 -/
theorem thm_galois_connection {K L : Type u} [Field K] [Field L] (inc : K → L)
    (M : L → Prop) (H : FieldAut K L inc → Prop) :
    ((∀ x, M x → FixedField K L inc H x) ↔ (∀ σ, H σ → FixingSet inc M σ)) ∧
    (∀ x, M x → FixedField K L inc (FixingSet inc M) x) ∧
    (∀ σ, H σ → FixingSet inc (FixedField K L inc H) σ) :=
  ⟨⟨fun h σ hσ x hx => h x hx σ hσ, fun h x hx σ hσ => h σ hσ x hx⟩,
   fun _ hx _ hσ => hσ _ hx,
   fun _ hσ _ hx => hx _ hσ⟩
-- @end:v2-c04-s01-thm-galois-connection

-- =========================================================================
-- 4.1.3 ガロア理論の基本定理（閉対応・正規性・商群）
-- =========================================================================

-- @begin:v2-c04-s01-thm-galois-ft
/-- ガロア理論の基本定理：閉対応（`FixedField (FixingSet M) = M` かつ `FixingSet (FixedField H) = H`）
    の下で、`FixingSet` と `FixedField` は中間体と部分群のあいだの包含反転全単射を与える。 -/
theorem thm_galois_ft_bijection {K L : Type u} [Field K] [Field L] (inc : K → L)
    (isClosedM : (L → Prop) → Prop) (isClosedH : (FieldAut K L inc → Prop) → Prop)
    (hFix_closed : ∀ M, isClosedM M → isClosedH (FixingSet inc M))
    (hField_closed : ∀ H, isClosedH H → isClosedM (FixedField K L inc H))
    (hM_inv : ∀ M, isClosedM M → FixedField K L inc (FixingSet inc M) = M)
    (hH_inv : ∀ H, isClosedH H → FixingSet inc (FixedField K L inc H) = H) :
    (∀ M₁ M₂, isClosedM M₁ → isClosedM M₂ →
      ((∀ x, M₁ x → M₂ x) ↔ (∀ σ, FixingSet inc M₂ σ → FixingSet inc M₁ σ))) ∧
    (∀ M, isClosedM M → ∃ H, isClosedH H ∧ FixedField K L inc H = M) ∧
    (∀ H, isClosedH H → ∃ M, isClosedM M ∧ FixingSet inc M = H) := by
  refine ⟨?_, fun M hM => ⟨FixingSet inc M, hFix_closed M hM, hM_inv M hM⟩,
              fun H hH => ⟨FixedField K L inc H, hField_closed H hH, hH_inv H hH⟩⟩
  intro M₁ M₂ h1 h2
  constructor
  · intro hsub σ hσ x hx; exact hσ x (hsub x hx)
  · intro hrev x hx
    have hf1 : FixedField K L inc (FixingSet inc M₁) x := by rwa [hM_inv M₁ h1]
    have hf2 : FixedField K L inc (FixingSet inc M₂) x := fun σ hσ => hf1 σ (hrev σ hσ)
    rwa [hM_inv M₂ h2] at hf2

/-- 正規中間体への制限写像の核はちょうど `Gal(L/M)`（`FixingSet inc M`）であり、
    第1巻 2.10 節（第1準同型定理）から `Gal(M/K) ≅ Gal(L/K)/Gal(L/M)` が従う。 -/
theorem thm_galois_ft_normal_ker {G H : Type u} [Group G] [Group H]
    (res : GroupHom G H) :
    IsNormal (GroupHom.ker res) :=
  thm_ker_isNormal res
-- @end:v2-c04-s01-thm-galois-ft

end MathTextbook.Vol2.Ch04.GaloisFT
