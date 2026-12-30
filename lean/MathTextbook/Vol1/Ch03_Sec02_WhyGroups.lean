import MathTextbook.Vol1.Ch02_Sec05_Homomorphism

/-
  MathTextbook — 第1巻 第3章 3.2「なぜ群を学ぶか」
  置換群（対称群）の構成とケーリーの定理（任意の群は置換群に埋め込める）の形式証明。
-/

namespace MathTextbook.Vol1.Ch03

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u

-- =========================================================================
-- 3.2.1 対称群（全単射の群）
-- =========================================================================

-- @begin:v1-c03-s02-thm-perm-group
/-- 集合 `X` 上の全単射全体の型（対称群 `S(X)`）。 -/
def Perm (X : Type u) : Type u :=
  { f : X → X // Bijective f }

theorem Perm.ext {X : Type u} {σ τ : Perm X} (h : ∀ x : X, σ.val x = τ.val x) : σ = τ :=
  Subtype.ext (funext h)

noncomputable instance {X : Type u} : Group (Perm X) where
  mul σ τ := ⟨σ.val ∘ τ.val, thm_bijective_comp τ.property σ.property⟩
  one := ⟨id, ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩⟩
  inv σ :=
    ⟨Classical.choose ((thm_bijective_iff_exists_inverse σ.val).mp σ.property), by
      have hspec := Classical.choose_spec ((thm_bijective_iff_exists_inverse σ.val).mp σ.property)
      exact (thm_bijective_iff_exists_inverse _).mpr ⟨σ.val, hspec.2, hspec.1⟩⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul σ := by
    apply Perm.ext
    intro x
    exact (Classical.choose_spec ((thm_bijective_iff_exists_inverse σ.val).mp σ.property)).1 x
  mul_inv σ := by
    apply Perm.ext
    intro x
    exact (Classical.choose_spec ((thm_bijective_iff_exists_inverse σ.val).mp σ.property)).2 x
-- @end:v1-c03-s02-thm-perm-group

-- =========================================================================
-- 3.2.2 ケーリーの定理
-- =========================================================================

-- @begin:v1-c03-s02-thm-cayley
/-- 左移動による表現 `G → S(G), g ↦ (x ↦ g * x)`。 -/
def leftRegularPerm {G : Type u} [Group G] (g : G) : Perm G :=
  ⟨fun x => g * x,
    (thm_bijective_iff_exists_inverse (fun x => g * x)).mpr
      ⟨fun x => g⁻¹ * x,
        fun x => by dsimp only; rw [← gmul_assoc, inv_gmul, one_gmul],
        fun x => by dsimp only; rw [← gmul_assoc, gmul_inv, one_gmul]⟩⟩

theorem thm_cayley {G : Type u} [Group G] :
    ∃ φ : GroupHom G (Perm G), Injective φ.toFun := by
  let φ : GroupHom G (Perm G) :=
    { toFun := leftRegularPerm
      map_mul := fun a b => by
        apply Perm.ext
        intro x
        exact gmul_assoc a b x }
  refine ⟨φ, ?_⟩
  apply (prop_hom_injective_iff_ker_trivial φ).mpr
  intro g hker
  have heq : (φ.toFun g).val e = (e : Perm G).val e :=
    congrFun (congrArg Subtype.val hker) e
  show g = e
  calc
    g = g * e := (gmul_one g).symm
    _ = e := heq
-- @end:v1-c03-s02-thm-cayley

end MathTextbook.Vol1.Ch03
