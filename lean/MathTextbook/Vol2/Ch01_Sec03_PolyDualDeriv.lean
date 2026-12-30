import MathTextbook.Vol2.Ch01_Sec01_RingHomIdeal

/-
  MathTextbook — 第2巻 第1章 1.3「多項式環・整域と双対数の環・形式的微分」
  多項式の代入準同型・双対数環 R[ε]/(ε²) と微分の対応・積の法則の形式証明。
-/

namespace MathTextbook.Vol2.Ch01.PolyDualDeriv

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal

universe u v

/-- 係数リストによる多項式表現（定数項が先頭）。 -/
abbrev Poly (R : Type u) := List R

/-- 多項式への代入評価（ホーナー法）。 -/
def eval {R : Type u} [CommRing R] (a : R) : Poly R → R
  | [] => Ring.zero
  | c :: cs => Ring.add c (Ring.mul a (eval a cs))

/-- 多項式の加算。 -/
def polyAdd {R : Type u} [CommRing R] : Poly R → Poly R → Poly R
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => Ring.add c d :: polyAdd cs ds

/-- スカラー倍。 -/
def polyScale {R : Type u} [CommRing R] (r : R) : Poly R → Poly R
  | [] => []
  | c :: cs => Ring.mul r c :: polyScale r cs

/-- 多項式の乗算。 -/
def polyMul {R : Type u} [CommRing R] : Poly R → Poly R → Poly R
  | [], _ => []
  | c :: cs, q => polyAdd (polyScale c q) (Ring.zero :: polyMul cs q)

private theorem add_interchange {R : Type u} [CommRing R] (a b c d : R) :
    Ring.add (Ring.add a b) (Ring.add c d) = Ring.add (Ring.add a c) (Ring.add b d) := by
  calc
    Ring.add (Ring.add a b) (Ring.add c d)
        = Ring.add a (Ring.add b (Ring.add c d)) := Ring.add_assoc _ _ _
    _ = Ring.add a (Ring.add (Ring.add b c) d) := by rw [← Ring.add_assoc b]
    _ = Ring.add a (Ring.add (Ring.add c b) d) := by rw [Ring.add_comm b c]
    _ = Ring.add a (Ring.add c (Ring.add b d)) := by rw [Ring.add_assoc c]
    _ = Ring.add (Ring.add a c) (Ring.add b d) := (Ring.add_assoc _ _ _).symm

-- =========================================================================
-- 1.3.1 多項式環の代入準同型
-- =========================================================================

-- @begin:v2-c01-s03-thm-poly-eval-hom
theorem thm_eval_add {R : Type u} [CommRing R] (a : R) :
    ∀ p q : Poly R, eval a (polyAdd p q) = Ring.add (eval a p) (eval a q)
  | [], q => (Ring.zero_add (eval a q)).symm
  | c :: cs, [] => (Ring.add_zero _).symm
  | c :: cs, d :: ds => by
    simp only [polyAdd, eval]
    rw [thm_eval_add a cs ds, Ring.left_distrib]
    exact add_interchange c d (Ring.mul a (eval a cs)) (Ring.mul a (eval a ds))

theorem thm_eval_scale {R : Type u} [CommRing R] (a r : R) :
    ∀ q : Poly R, eval a (polyScale r q) = Ring.mul r (eval a q)
  | [] => (prop_ring_mul_zero r).symm
  | d :: ds => by
    simp only [polyScale, eval]
    rw [thm_eval_scale a r ds, Ring.left_distrib]
    congr 1
    calc
      Ring.mul a (Ring.mul r (eval a ds))
          = Ring.mul (Ring.mul a r) (eval a ds) := (Ring.mul_assoc _ _ _).symm
      _ = Ring.mul (Ring.mul r a) (eval a ds) := by rw [CommRing.mul_comm a r]
      _ = Ring.mul r (Ring.mul a (eval a ds)) := Ring.mul_assoc _ _ _

theorem thm_eval_mul {R : Type u} [CommRing R] (a : R) :
    ∀ p q : Poly R, eval a (polyMul p q) = Ring.mul (eval a p) (eval a q)
  | [], q => (prop_ring_zero_mul (eval a q)).symm
  | c :: cs, q => by
    simp only [polyMul, eval]
    rw [thm_eval_add, thm_eval_scale]
    simp only [eval, Ring.zero_add]
    rw [thm_eval_mul a cs q, Ring.right_distrib, Ring.mul_assoc]
-- @end:v2-c01-s03-thm-poly-eval-hom

-- =========================================================================
-- 1.3.2 双対数環 R[ε]/(ε²) と微分の対応
-- =========================================================================

/-- 双対数環 `R[ε]/(ε²)` の元 `a + bε`。 -/
structure Dual (R : Type u) where
  fst : R
  snd : R

@[ext]
theorem Dual.ext {R : Type u} {x y : Dual R} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by
  cases x; cases y; simp_all

instance dualCommRing {R : Type u} [CommRing R] : CommRing (Dual R) where
  add x y := ⟨Ring.add x.fst y.fst, Ring.add x.snd y.snd⟩
  zero := ⟨Ring.zero, Ring.zero⟩
  neg x := ⟨Ring.neg x.fst, Ring.neg x.snd⟩
  mul x y := ⟨Ring.mul x.fst y.fst, Ring.add (Ring.mul x.fst y.snd) (Ring.mul x.snd y.fst)⟩
  one := ⟨Ring.one, Ring.zero⟩
  add_assoc a b c := Dual.ext (Ring.add_assoc _ _ _) (Ring.add_assoc _ _ _)
  zero_add a := Dual.ext (Ring.zero_add _) (Ring.zero_add _)
  add_zero a := Dual.ext (Ring.add_zero _) (Ring.add_zero _)
  neg_add a := Dual.ext (Ring.neg_add _) (Ring.neg_add _)
  add_neg a := Dual.ext (Ring.add_neg _) (Ring.add_neg _)
  add_comm a b := Dual.ext (Ring.add_comm _ _) (Ring.add_comm _ _)
  mul_assoc a b c := Dual.ext (Ring.mul_assoc _ _ _) (by
    simp only [Ring.left_distrib, Ring.right_distrib, Ring.mul_assoc, Ring.add_assoc])
  one_mul a := Dual.ext (Ring.one_mul _) (by
    show Ring.add (Ring.mul Ring.one a.snd) (Ring.mul Ring.zero a.fst) = a.snd
    rw [Ring.one_mul, prop_ring_zero_mul, Ring.add_zero])
  mul_one a := Dual.ext (Ring.mul_one _) (by
    show Ring.add (Ring.mul a.fst Ring.zero) (Ring.mul a.snd Ring.one) = a.snd
    rw [prop_ring_mul_zero, Ring.zero_add, Ring.mul_one])
  left_distrib a b c := Dual.ext (Ring.left_distrib _ _ _) (by
    simp only [Ring.left_distrib]
    exact add_interchange _ _ _ _)
  right_distrib a b c := Dual.ext (Ring.right_distrib _ _ _) (by
    simp only [Ring.right_distrib]
    exact add_interchange _ _ _ _)
  mul_comm a b := Dual.ext (CommRing.mul_comm _ _) (by
    rw [Ring.add_comm, CommRing.mul_comm a.fst b.snd, CommRing.mul_comm a.snd b.fst])

/-- 環 `R` から `S` への `φ`-微分（ライプニッツ律を満たす加法写像）。 -/
structure Derivation {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : RingHom R S) where
  toFun : R → S
  map_zero : toFun Ring.zero = Ring.zero
  map_add : ∀ a b, toFun (Ring.add a b) = Ring.add (toFun a) (toFun b)
  leibniz : ∀ a b, toFun (Ring.mul a b) = Ring.add (Ring.mul (φ.toFun a) (toFun b))
                                                   (Ring.mul (toFun a) (φ.toFun b))

-- @begin:v2-c01-s03-thm-dual-deriv
theorem thm_dual_hom_iff_derivation {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : RingHom R S) (d : R → S) :
    (∃ ψ : RingHom R (Dual S), ∀ r, ψ.toFun r = ⟨φ.toFun r, d r⟩) ↔
    (d Ring.zero = Ring.zero ∧
     (∀ a b, d (Ring.add a b) = Ring.add (d a) (d b)) ∧
     (∀ a b, d (Ring.mul a b) = Ring.add (Ring.mul (φ.toFun a) (d b))
                                         (Ring.mul (d a) (φ.toFun b)))) := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := congrArg Dual.snd ψ.map_zero
      rw [hψ] at h; exact h
    · intro a b
      have h := congrArg Dual.snd (ψ.map_add a b)
      rw [hψ, hψ, hψ] at h; exact h
    · intro a b
      have h := congrArg Dual.snd (ψ.map_mul a b)
      rw [hψ, hψ, hψ] at h; exact h
  · rintro ⟨hd0, hdadd, hdleib⟩
    have hd1 : d Ring.one = Ring.zero := by
      have h := hdleib Ring.one Ring.one
      rw [Ring.mul_one, φ.map_one, Ring.one_mul, Ring.mul_one] at h
      have h2 : Ring.add (d Ring.one) (d Ring.one) = Ring.add (d Ring.one) Ring.zero := by
        rw [← h, Ring.add_zero]
      calc
        d Ring.one = Ring.add Ring.zero (d Ring.one) := (Ring.zero_add _).symm
        _ = Ring.add (Ring.add (Ring.neg (d Ring.one)) (d Ring.one)) (d Ring.one) := by rw [Ring.neg_add]
        _ = Ring.add (Ring.neg (d Ring.one)) (Ring.add (d Ring.one) (d Ring.one)) := Ring.add_assoc _ _ _
        _ = Ring.add (Ring.neg (d Ring.one)) (Ring.add (d Ring.one) Ring.zero) := by rw [h2]
        _ = Ring.add (Ring.add (Ring.neg (d Ring.one)) (d Ring.one)) Ring.zero := (Ring.add_assoc _ _ _).symm
        _ = Ring.zero := by rw [Ring.neg_add, Ring.zero_add]
    refine ⟨{
      toFun := fun r => ⟨φ.toFun r, d r⟩
      map_one := Dual.ext φ.map_one hd1
      map_zero := Dual.ext φ.map_zero hd0
      map_add := fun a b => Dual.ext (φ.map_add a b) (hdadd a b)
      map_mul := fun a b => Dual.ext (φ.map_mul a b) (hdleib a b)
    }, fun _ => rfl⟩
-- @end:v2-c01-s03-thm-dual-deriv

-- =========================================================================
-- 1.3.3 多項式の形式的微分の積の法則
-- =========================================================================

/-- 1 ステップ定数シフト `c ↦ c + 1` を使う簡潔な形式的微分：`(a₀ + x p)' = p + x p'`。 -/
def deriv {R : Type u} [CommRing R] : Poly R → Poly R
  | [] => []
  | _ :: cs => polyAdd cs (Ring.zero :: deriv cs)

-- @begin:v2-c01-s03-prop-poly-deriv-leibniz
theorem prop_eval_deriv_add {R : Type u} [CommRing R] (a : R) :
    ∀ p q : Poly R, eval a (deriv (polyAdd p q)) = Ring.add (eval a (deriv p)) (eval a (deriv q))
  | [], q => (Ring.zero_add _).symm
  | c :: cs, [] => (Ring.add_zero _).symm
  | c :: cs, d :: ds => by
    simp only [polyAdd, deriv]
    rw [thm_eval_add, thm_eval_add]
    have h1 : eval a (Ring.zero :: deriv (polyAdd cs ds)) = Ring.mul a (eval a (deriv (polyAdd cs ds))) := by
      simp only [eval, Ring.zero_add]
    have h2 : eval a (polyAdd cs (Ring.zero :: deriv cs))
        = Ring.add (eval a cs) (Ring.mul a (eval a (deriv cs))) := by
      rw [thm_eval_add]; simp only [eval, Ring.zero_add]
    have h3 : eval a (polyAdd ds (Ring.zero :: deriv ds))
        = Ring.add (eval a ds) (Ring.mul a (eval a (deriv ds))) := by
      rw [thm_eval_add]; simp only [eval, Ring.zero_add]
    rw [h1, h2, h3, prop_eval_deriv_add a cs ds, Ring.left_distrib]
    exact add_interchange _ _ _ _

theorem prop_eval_deriv_scale {R : Type u} [CommRing R] (a r : R) :
    ∀ q : Poly R, eval a (deriv (polyScale r q)) = Ring.mul r (eval a (deriv q))
  | [] => (prop_ring_mul_zero r).symm
  | d :: ds => by
    simp only [polyScale, deriv]
    rw [thm_eval_add, thm_eval_add]
    simp only [eval, Ring.zero_add]
    rw [thm_eval_scale, prop_eval_deriv_scale a r ds, Ring.left_distrib]
    congr 1
    calc
      Ring.mul a (Ring.mul r (eval a (deriv ds)))
          = Ring.mul (Ring.mul a r) (eval a (deriv ds)) := (Ring.mul_assoc _ _ _).symm
      _ = Ring.mul (Ring.mul r a) (eval a (deriv ds)) := by rw [CommRing.mul_comm a r]
      _ = Ring.mul r (Ring.mul a (eval a (deriv ds))) := Ring.mul_assoc _ _ _

theorem prop_eval_deriv_mul {R : Type u} [CommRing R] (a : R) :
    ∀ p q : Poly R,
      eval a (deriv (polyMul p q))
        = Ring.add (Ring.mul (eval a (deriv p)) (eval a q))
                   (Ring.mul (eval a p) (eval a (deriv q)))
  | [], q => by
    simp only [polyMul, deriv, eval, prop_ring_zero_mul, Ring.zero_add]
  | c :: cs, q => by
    simp only [polyMul]
    rw [prop_eval_deriv_add]
    rw [prop_eval_deriv_scale]
    simp only [deriv, eval]
    rw [thm_eval_add, thm_eval_add]
    simp only [eval, Ring.zero_add]
    rw [prop_eval_deriv_mul a cs q, thm_eval_mul]
    rw [Ring.right_distrib, Ring.left_distrib, Ring.right_distrib, Ring.mul_assoc]
    have hmul : Ring.mul a (Ring.mul (eval a (deriv cs)) (eval a q))
        = Ring.mul (Ring.mul a (eval a (deriv cs))) (eval a q) := (Ring.mul_assoc _ _ _).symm
    have hmul2 : Ring.mul a (Ring.mul (eval a cs) (eval a (deriv q)))
        = Ring.mul (Ring.mul a (eval a cs)) (eval a (deriv q)) := (Ring.mul_assoc _ _ _).symm
    rw [hmul, hmul2]
    calc
      Ring.add (Ring.mul c (eval a (deriv q)))
          (Ring.add (Ring.mul (eval a cs) (eval a q))
            (Ring.add (Ring.mul (Ring.mul a (eval a (deriv cs))) (eval a q))
                      (Ring.mul (Ring.mul a (eval a cs)) (eval a (deriv q)))))
          = Ring.add (Ring.mul c (eval a (deriv q)))
              (Ring.add (Ring.add (Ring.mul (eval a cs) (eval a q))
                                  (Ring.mul (Ring.mul a (eval a (deriv cs))) (eval a q)))
                        (Ring.mul (Ring.mul a (eval a cs)) (eval a (deriv q)))) := by
            rw [Ring.add_assoc (Ring.mul (eval a cs) (eval a q))]
      _ = Ring.add (Ring.add (Ring.mul (eval a cs) (eval a q))
                             (Ring.mul (Ring.mul a (eval a (deriv cs))) (eval a q)))
                   (Ring.add (Ring.mul c (eval a (deriv q)))
                             (Ring.mul (Ring.mul a (eval a cs)) (eval a (deriv q)))) := by
            rw [← Ring.add_assoc (Ring.mul c (eval a (deriv q))),
                Ring.add_comm (Ring.mul c (eval a (deriv q)))
                  (Ring.add (Ring.mul (eval a cs) (eval a q)) _),
                Ring.add_assoc]
-- @end:v2-c01-s03-prop-poly-deriv-leibniz

end MathTextbook.Vol2.Ch01.PolyDualDeriv
