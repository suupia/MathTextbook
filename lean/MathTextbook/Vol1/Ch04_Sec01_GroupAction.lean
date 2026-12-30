import MathTextbook.Vol1.Ch03_Sec02_WhyGroups
import MathTextbook.Vol1.Ch02_Sec06_CosetsLagrange

/-
  MathTextbook — 第1巻 第4章 4.1「群の作用」
  群作用と S(X) への準同型の同値性・軌道・安定化群定理・共役類と類等式の形式証明。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02
open MathTextbook.Vol1.Ch03

universe u v

/-- 群 `G` の集合 `X` への左作用。 -/
structure GroupAction (G : Type u) (X : Type v) [Group G] where
  smul : G → X → X
  one_smul : ∀ x : X, smul e x = x
  mul_smul : ∀ (a b : G) (x : X), smul (a * b) x = smul a (smul b x)

/-- 元 `x ∈ X` の軌道 `G・x`。 -/
def Orbit {G : Type u} {X : Type v} [Group G] (act : GroupAction G X) (x : X) : Set X :=
  fun y => ∃ g : G, act.smul g x = y

/-- 元 `x ∈ X` の安定化群 `Stab_G(x) = { g ∈ G | g・x = x }`。 -/
def Stab {G : Type u} {X : Type v} [Group G] (act : GroupAction G X) (x : X) : Subgroup G where
  carrier g := act.smul g x = x
  one_mem := act.one_smul x
  mul_mem := fun {a b} ha hb => by
    show act.smul (a * b) x = x
    rw [act.mul_smul, hb, ha]
  inv_mem := fun {a} ha => by
    show act.smul a⁻¹ x = x
    calc
      act.smul a⁻¹ x = act.smul a⁻¹ (act.smul a x) := by rw [ha]
      _ = act.smul (a⁻¹ * a) x := (act.mul_smul a⁻¹ a x).symm
      _ = act.smul e x := by rw [inv_gmul]
      _ = x := act.one_smul x

/-- 作用の不動点集合 `X^G`。 -/
def FixedPoints {G : Type u} {X : Type v} [Group G] (act : GroupAction G X) : Set X :=
  fun x => ∀ g : G, act.smul g x = x

-- =========================================================================
-- 4.1.1 群作用と準同型 G → S(X) の対応
-- =========================================================================

-- @begin:v1-c04-s01-prop-action-equiv-hom
def actionToHom {G : Type u} {X : Type v} [Group G] (act : GroupAction G X) :
    GroupHom G (Perm X) where
  toFun g :=
    ⟨fun x => act.smul g x,
      (thm_bijective_iff_exists_inverse (fun x => act.smul g x)).mpr
        ⟨fun x => act.smul g⁻¹ x,
          fun x => by dsimp only; rw [← act.mul_smul, inv_gmul, act.one_smul],
          fun x => by dsimp only; rw [← act.mul_smul, gmul_inv, act.one_smul]⟩⟩
  map_mul a b := by
    apply Perm.ext
    intro x
    exact act.mul_smul a b x

def homToAction {G : Type u} {X : Type v} [Group G] (φ : GroupHom G (Perm X)) :
    GroupAction G X where
  smul g x := (φ.toFun g).val x
  one_smul x := by
    rw [prop_hom_map_one φ]
    rfl
  mul_smul a b x := by
    rw [φ.map_mul]
    rfl

theorem prop_action_equiv_hom {G : Type u} {X : Type v} [Group G] :
    Bijective (actionToHom (G := G) (X := X)) := by
  apply (thm_bijective_iff_exists_inverse (actionToHom (G := G) (X := X))).mpr
  refine ⟨homToAction, ?_, ?_⟩
  · intro act
    cases act
    rfl
  · intro φ
    apply GroupHom.ext
    intro g
    apply Perm.ext
    intro x
    rfl
-- @end:v1-c04-s01-prop-action-equiv-hom

-- =========================================================================
-- 4.1.2 軌道・安定化群定理
-- =========================================================================

-- @begin:v1-c04-s01-thm-orbit-stabilizer
theorem thm_orbit_stabilizer {G : Type u} {X : Type v} [Group G]
    (act : GroupAction G X) (x : X) :
    Equipotent
      (Quotient (leftCosetSetoid (Stab act x)))
      { y : X // Orbit act x y } := by
  let f : Quotient (leftCosetSetoid (Stab act x)) → { y : X // Orbit act x y } :=
    Quotient.lift (fun g => ⟨act.smul g x, ⟨g, rfl⟩⟩) fun g₁ g₂ hrel => by
      apply Subtype.ext
      have hstab : act.smul (g₁⁻¹ * g₂) x = x := hrel
      calc
        act.smul g₁ x = act.smul g₁ (act.smul (g₁⁻¹ * g₂) x) := by rw [hstab]
        _ = act.smul (g₁ * (g₁⁻¹ * g₂)) x := (act.mul_smul _ _ _).symm
        _ = act.smul g₂ x := by rw [← gmul_assoc, gmul_inv, one_gmul]
  refine ⟨f, ?_, ?_⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ heq
    intro g₁ g₂ hsub
    apply Quotient.sound
    show act.smul (g₁⁻¹ * g₂) x = x
    have hsm : act.smul g₁ x = act.smul g₂ x := congrArg Subtype.val hsub
    calc
      act.smul (g₁⁻¹ * g₂) x = act.smul g₁⁻¹ (act.smul g₂ x) := act.mul_smul _ _ _
      _ = act.smul g₁⁻¹ (act.smul g₁ x) := by rw [hsm]
      _ = act.smul (g₁⁻¹ * g₁) x := (act.mul_smul _ _ _).symm
      _ = act.smul e x := by rw [inv_gmul]
      _ = x := act.one_smul x
  · rintro ⟨y, g, rfl⟩
    exact ⟨Quotient.mk (leftCosetSetoid (Stab act x)) g, rfl⟩

theorem thm_orbit_stabilizer_finite {G : Type u} {X : Type v} [Group G]
    (act : GroupAction G X) (x : X) {n m k : Nat}
    (hG : Equipotent G (Fin n))
    (hStab : Equipotent (Stab act x).Elem (Fin m))
    (hOrb : Equipotent { y : X // Orbit act x y } (Fin k)) :
    n = k * m ∧ m ∣ n := by
  have hIdx : Equipotent (Quotient (leftCosetSetoid (Stab act x))) (Fin k) :=
    prop_equipotent_trans (thm_orbit_stabilizer act x) hOrb
  exact thm_lagrange (Stab act x) hG hStab hIdx
-- @end:v1-c04-s01-thm-orbit-stabilizer

-- =========================================================================
-- 4.1.3 共役作用と中心化群（類等式の基礎）
-- =========================================================================

/-- 群 `G` の自分自身への共役作用 `(g, x) ↦ gxg⁻¹`。 -/
def conjAction (G : Type u) [Group G] : GroupAction G G where
  smul g x := g * x * g⁻¹
  one_smul x := by rw [one_gmul, prop_inv_one, gmul_one]
  mul_smul a b x := by
    rw [prop_inv_mul_rev]
    simp only [gmul_assoc]

/-- 元 `x` の中心化群 `C_G(x) = { g ∈ G | gx = xg }`。 -/
def Centralizer {G : Type u} [Group G] (x : G) : Subgroup G :=
  Stab (conjAction G) x

-- @begin:v1-c04-s01-thm-class-equation
theorem thm_conj_stab_iff_comm {G : Type u} [Group G] (x g : G) :
    (Centralizer x).carrier g ↔ g * x = x * g := by
  constructor
  · intro h
    have h' : g * x * g⁻¹ = x := h
    calc
      g * x = (g * x * g⁻¹) * g := by rw [gmul_assoc (g * x) g⁻¹ g, inv_gmul, gmul_one]
      _ = x * g := by rw [h']
  · intro h
    show g * x * g⁻¹ = x
    rw [h, gmul_assoc x g g⁻¹, gmul_inv, gmul_one]

theorem thm_conj_fixed_iff_center {G : Type u} [Group G] (x : G) :
    FixedPoints (conjAction G) x ↔ ∀ g : G, x * g = g * x := by
  constructor
  · intro h g
    exact ((thm_conj_stab_iff_comm x g).mp (h g)).symm
  · intro h g
    exact (thm_conj_stab_iff_comm x g).mpr (h g).symm

theorem thm_conj_class_equipotent {G : Type u} [Group G] (x : G) :
    Equipotent
      (Quotient (leftCosetSetoid (Centralizer x)))
      { y : G // Orbit (conjAction G) x y } :=
  thm_orbit_stabilizer (conjAction G) x
-- @end:v1-c04-s01-thm-class-equation

end MathTextbook.Vol1.Ch04
