import MathTextbook.Vol1.Ch03_Sec02_WhyGroups
import MathTextbook.Vol1.Ch02_Sec10_IsoTheorems

/-
  MathTextbook — 第1巻 第3章 3.3「群のどのような性質を調べるか」
  自己同型群 Aut(G)・内部自己同型群 Inn(G) ≅ G/Z(G)・単純群の準同型二分法の形式証明。
-/

namespace MathTextbook.Vol1.Ch03

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u v

/-- 群 `G` の自己同型全体の型 `Aut(G)`。 -/
def Aut (G : Type u) [Group G] : Type u :=
  { φ : GroupHom G G // IsGroupIso φ }

theorem Aut.ext {G : Type u} [Group G] {φ ψ : Aut G}
    (h : ∀ x : G, φ.val.toFun x = ψ.val.toFun x) : φ = ψ :=
  Subtype.ext (GroupHom.ext h)

noncomputable instance {G : Type u} [Group G] : Group (Aut G) where
  mul φ ψ := ⟨φ.val.comp ψ.val, prop_iso_comp ψ.property φ.property⟩
  one := ⟨GroupHom.id G, ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩⟩
  inv φ :=
    ⟨Classical.choose (prop_iso_exists_inv_hom φ.val φ.property),
      (Classical.choose_spec (prop_iso_exists_inv_hom φ.val φ.property)).1⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul φ := by
    apply Aut.ext
    intro x
    exact (Classical.choose_spec (prop_iso_exists_inv_hom φ.val φ.property)).2.1 x
  mul_inv φ := by
    apply Aut.ext
    intro x
    exact (Classical.choose_spec (prop_iso_exists_inv_hom φ.val φ.property)).2.2 x

/-- 群 `G` の中心 `Z(G)`。 -/
def Center (G : Type u) [Group G] : Subgroup G where
  carrier z := ∀ g : G, z * g = g * z
  one_mem g := by rw [one_gmul, gmul_one]
  mul_mem := fun {a b} ha hb g => by
    calc
      (a * b) * g = a * (b * g) := gmul_assoc _ _ _
      _ = a * (g * b) := by rw [hb g]
      _ = (a * g) * b := (gmul_assoc _ _ _).symm
      _ = (g * a) * b := by rw [ha g]
      _ = g * (a * b) := gmul_assoc _ _ _
  inv_mem := fun {a} ha g => by
    calc
      a⁻¹ * g = a⁻¹ * (g * (a * a⁻¹)) := by rw [gmul_inv, gmul_one]
      _ = a⁻¹ * ((g * a) * a⁻¹) := by rw [← gmul_assoc g a a⁻¹]
      _ = a⁻¹ * ((a * g) * a⁻¹) := by rw [ha g]
      _ = (a⁻¹ * a) * (g * a⁻¹) := by
        rw [← gmul_assoc a⁻¹ (a * g) a⁻¹, ← gmul_assoc a⁻¹ a g, gmul_assoc]
      _ = g * a⁻¹ := by rw [inv_gmul, one_gmul]

-- =========================================================================
-- 3.3.1 内部自己同型群 Inn(G) ≅ G/Z(G)
-- =========================================================================

-- @begin:v1-c03-s03-prop-inner-aut
/-- 共役による内部自己同型 `g ↦ (x ↦ gxg⁻¹)`。 -/
def conjAut {G : Type u} [Group G] (g : G) : Aut G :=
  ⟨{ toFun := fun x => g * x * g⁻¹
     map_mul := fun x y => by
       calc
         g * (x * y) * g⁻¹ = g * (x * (e * y)) * g⁻¹ := by rw [one_gmul]
         _ = g * (x * ((g⁻¹ * g) * y)) * g⁻¹ := by rw [inv_gmul]
         _ = (g * x * g⁻¹) * (g * y * g⁻¹) := by simp only [gmul_assoc] },
    (thm_bijective_iff_exists_inverse (fun x => g * x * g⁻¹)).mpr
      ⟨fun x => g⁻¹ * x * g,
        fun x => by
          simp only [gmul_assoc]
          rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one],
        fun x => by
          simp only [gmul_assoc]
          rw [← gmul_assoc g g⁻¹ _, gmul_inv, one_gmul, gmul_one]⟩⟩

def conjHom (G : Type u) [Group G] : GroupHom G (Aut G) where
  toFun := conjAut
  map_mul a b := by
    apply Aut.ext
    intro x
    show (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹
    rw [prop_inv_mul_rev]
    simp only [gmul_assoc]

theorem prop_conjHom_ker_eq_center (G : Type u) [Group G] :
    (conjHom G).ker = Center G := by
  apply Subgroup.ext
  intro z
  constructor
  · intro hz g
    have heq : z * g * z⁻¹ = g := congrFun (congrArg (fun f : Aut G => f.val.toFun) hz) g
    calc
      z * g = (z * g * z⁻¹) * z := by
        rw [gmul_assoc (z * g) z⁻¹ z, inv_gmul, gmul_one]
      _ = g * z := by rw [heq]
  · intro hz
    apply Aut.ext
    intro g
    show z * g * z⁻¹ = g
    rw [hz g, gmul_assoc g z z⁻¹, gmul_inv, gmul_one]

theorem prop_inner_aut_iso (G : Type u) [Group G] :
    ∃ ψ : @GroupHom (Quotient (leftCosetSetoid (conjHom G).ker)) (conjHom G).im.Elem
        (quotientGroup (conjHom G).ker (thm_ker_isNormal (conjHom G))) _,
      @IsGroupIso (Quotient (leftCosetSetoid (conjHom G).ker)) (conjHom G).im.Elem
        (quotientGroup (conjHom G).ker (thm_ker_isNormal (conjHom G))) _ ψ := by
  obtain ⟨ψ, hiso, _⟩ := thm_first_iso (conjHom G)
  exact ⟨ψ, hiso⟩
-- @end:v1-c03-s03-prop-inner-aut

-- =========================================================================
-- 3.3.2 単純群の準同型二分法
-- =========================================================================

/-- 群 `G` が単純群であること（正規部分群が `{e}` と `G` のみ）。 -/
def IsSimple (G : Type u) [Group G] : Prop :=
  (∃ g : G, g ≠ e) ∧
    ∀ N : Subgroup G, IsNormal N → (∀ x, N.carrier x → x = e) ∨ (∀ x, N.carrier x)

-- @begin:v1-c03-s03-thm-simple-hom-dichotomy
theorem thm_simple_hom_dichotomy {G : Type u} {H : Type v} [Group G] [Group H]
    (hS : IsSimple G) (φ : GroupHom G H) :
    (∀ x : G, φ.toFun x = e) ∨ Injective φ.toFun := by
  cases hS.2 φ.ker (thm_ker_isNormal φ) with
  | inl htriv => exact Or.inr ((prop_hom_injective_iff_ker_trivial φ).mpr htriv)
  | inr hall => exact Or.inl hall
-- @end:v1-c03-s03-thm-simple-hom-dichotomy

end MathTextbook.Vol1.Ch03
