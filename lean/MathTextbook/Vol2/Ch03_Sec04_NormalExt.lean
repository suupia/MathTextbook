import MathTextbook.Vol2.Ch01_Sec03_PolyDualDeriv

/-
  MathTextbook — 第2巻 第3章 3.4「正規拡大」
  分解体の K-埋め込みによる不変性と、正規拡大の中間体への遺伝の形式証明。
-/

namespace MathTextbook.Vol2.Ch03.NormalExt

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal
open MathTextbook.Vol2.Ch01.PolyDualDeriv

universe u

-- =========================================================================
-- 3.4.1 K-埋め込みは多項式の根を根へ写す
-- =========================================================================

-- @begin:v2-c03-s04-thm-normal-aut-invariance
/-- 係数が `K` に属する多項式 `f ∈ K[x]` に `K`-準同型 `σ : L → L'` を施すと根が根へ写る。 -/
theorem thm_hom_maps_root {K L L' : Type u} [CommRing K] [CommRing L] [CommRing L']
    (iL : RingHom K L) (iL' : RingHom K L') (σ : RingHom L L')
    (hfix : ∀ k : K, σ.toFun (iL.toFun k) = iL'.toFun k) :
    ∀ (f : Poly K) (α : L),
      σ.toFun (eval α (f.map iL.toFun)) = eval (σ.toFun α) (f.map iL'.toFun)
  | [], _ => σ.map_zero
  | c :: cs, α => by
    simp only [List.map, eval]
    rw [σ.map_add, σ.map_mul, hfix c, thm_hom_maps_root iL iL' σ hfix cs α]

theorem thm_hom_preserves_roots {K L L' : Type u} [CommRing K] [CommRing L] [CommRing L']
    (iL : RingHom K L) (iL' : RingHom K L') (σ : RingHom L L')
    (hfix : ∀ k : K, σ.toFun (iL.toFun k) = iL'.toFun k)
    (f : Poly K) (α : L) (hroot : eval α (f.map iL.toFun) = Ring.zero) :
    eval (σ.toFun α) (f.map iL'.toFun) = Ring.zero := by
  rw [← thm_hom_maps_root iL iL' σ hfix f α, hroot, σ.map_zero]
-- @end:v2-c03-s04-thm-normal-aut-invariance

-- =========================================================================
-- 3.4.2 正規拡大は中間体 M に対しても正規
-- =========================================================================

-- @begin:v2-c03-s04-prop-normal-tower
/-- 正規性の中間体への遺伝：すべての `M`-埋め込みは特に `K`-埋め込みである。 -/
theorem prop_normal_tower_clean {K M L Ω : Type u}
    (iKM : K → M) (iML : M → L) (iLΩ : L → Ω)
    (IsNormalOver : (K → L) → Prop)
    (hsplit : ∀ (f : K → L), IsNormalOver f →
      (∀ σ : L → Ω, (∀ k, σ (f k) = iLΩ (f k)) → ∀ x, ∃ y, σ x = iLΩ y)) :
    ∀ (_hN : IsNormalOver (fun k => iML (iKM k)))
      (σ : L → Ω), (∀ m : M, σ (iML m) = iLΩ (iML m)) →
      ∀ x : L, ∃ y : L, σ x = iLΩ y := by
  intro hN σ hσM x
  exact hsplit (fun k => iML (iKM k)) hN σ (fun k => hσM (iKM k)) x
-- @end:v2-c03-s04-prop-normal-tower

end MathTextbook.Vol2.Ch03.NormalExt
