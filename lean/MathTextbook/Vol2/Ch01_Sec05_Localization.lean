import MathTextbook.Vol2.Ch01_Sec01_RingHomIdeal

/-
  MathTextbook — 第2巻 第1章 1.5「局所化と商体」
  乗法閉集合 S による局所化 S⁻¹R の環構造・普遍性・商体の形式証明。
-/

namespace MathTextbook.Vol2.Ch01.Localization

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal

universe u v

/-- 乗法閉集合。 -/
structure MulClosed (R : Type u) [CommRing R] where
  carrier : R → Prop
  one_mem : carrier Ring.one
  mul_mem : ∀ {a b}, carrier a → carrier b → carrier (Ring.mul a b)

/-- 局所化 `S⁻¹R` の代表元（分子 `num`, 分母 `den ∈ S`）。 -/
structure LocPair (R : Type u) [CommRing R] (S : MulClosed R) where
  num : R
  den : R
  den_mem : S.carrier den

private local instance commRingMulAssoc {R : Type u} [CommRing R] :
    Std.Associative (α := R) Ring.mul := ⟨Ring.mul_assoc⟩

private local instance commRingMulComm {R : Type u} [CommRing R] :
    Std.Commutative (α := R) Ring.mul := ⟨CommRing.mul_comm⟩

private local instance commRingAddAssoc {R : Type u} [CommRing R] :
    Std.Associative (α := R) Ring.add := ⟨Ring.add_assoc⟩

private local instance commRingAddComm {R : Type u} [CommRing R] :
    Std.Commutative (α := R) Ring.add := ⟨Ring.add_comm⟩

/-- 同値関係 `(a, s) ~ (b, t) ⟺ ∃ u ∈ S, u (ta - sb) = 0`。 -/
def locSetoid {R : Type u} [CommRing R] (S : MulClosed R) : Setoid (LocPair R S) where
  r p q := ∃ u : R, S.carrier u ∧
    Ring.mul u (Ring.mul q.den p.num) = Ring.mul u (Ring.mul p.den q.num)
  iseqv := {
    refl p := ⟨Ring.one, S.one_mem, rfl⟩
    symm := fun ⟨u, hu, heq⟩ => ⟨u, hu, heq.symm⟩
    trans := by
      rintro ⟨a, s, hs⟩ ⟨b, t, ht⟩ ⟨c, w, hw⟩ ⟨u, hu, h1⟩ ⟨v, hv, h2⟩
      dsimp only at h1 h2 ⊢
      refine ⟨Ring.mul (Ring.mul u v) t, S.mul_mem (S.mul_mem hu hv) ht, ?_⟩
      calc
        Ring.mul (Ring.mul (Ring.mul u v) t) (Ring.mul w a)
            = Ring.mul (Ring.mul v w) (Ring.mul u (Ring.mul t a)) := by ac_rfl
        _ = Ring.mul (Ring.mul v w) (Ring.mul u (Ring.mul s b)) := by rw [h1]
        _ = Ring.mul (Ring.mul u s) (Ring.mul v (Ring.mul w b)) := by ac_rfl
        _ = Ring.mul (Ring.mul u s) (Ring.mul v (Ring.mul t c)) := by rw [h2]
        _ = Ring.mul (Ring.mul (Ring.mul u v) t) (Ring.mul s c) := by ac_rfl
  }

/-- 局所化環 `S⁻¹R`。 -/
def Loc (R : Type u) [CommRing R] (S : MulClosed R) : Type u :=
  Quotient (locSetoid S)

def mkLoc {R : Type u} [CommRing R] (S : MulClosed R) (a s : R) (hs : S.carrier s) : Loc R S :=
  Quotient.mk (locSetoid S) ⟨a, s, hs⟩

private theorem loc_ac_mul {R : Type u} [CommRing R] (a b c d : R) :
    Ring.mul (Ring.mul a b) (Ring.mul c d) = Ring.mul (Ring.mul a c) (Ring.mul b d) := by
  calc
    Ring.mul (Ring.mul a b) (Ring.mul c d)
        = Ring.mul a (Ring.mul b (Ring.mul c d)) := Ring.mul_assoc _ _ _
    _ = Ring.mul a (Ring.mul (Ring.mul b c) d) := by rw [← Ring.mul_assoc b]
    _ = Ring.mul a (Ring.mul (Ring.mul c b) d) := by rw [CommRing.mul_comm b c]
    _ = Ring.mul a (Ring.mul c (Ring.mul b d)) := by rw [Ring.mul_assoc c]
    _ = Ring.mul (Ring.mul a c) (Ring.mul b d) := (Ring.mul_assoc _ _ _).symm

-- =========================================================================
-- 1.5.1 局所化 S⁻¹R の可換環構造
-- =========================================================================

-- @begin:v2-c01-s05-thm-localization-ring
instance locCommRing {R : Type u} [CommRing R] (S : MulClosed R) : CommRing (Loc R S) where
  add := Quotient.lift₂
    (fun p q => mkLoc S (Ring.add (Ring.mul q.den p.num) (Ring.mul p.den q.num))
                        (Ring.mul p.den q.den) (S.mul_mem p.den_mem q.den_mem))
    (by
      rintro ⟨a₁, s₁, hs₁⟩ ⟨b₁, t₁, ht₁⟩ ⟨a₂, s₂, hs₂⟩ ⟨b₂, t₂, ht₂⟩ ⟨u, hu, h1⟩ ⟨v, hv, h2⟩
      apply Quotient.sound
      refine ⟨Ring.mul u v, S.mul_mem hu hv, ?_⟩
      simp only [Ring.left_distrib]
      dsimp only at h1 h2 ⊢
      have p1 : Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₂ t₂) (Ring.mul t₁ a₁))
          = Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₁ t₁) (Ring.mul t₂ a₂)) := by
        calc Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₂ t₂) (Ring.mul t₁ a₁))
            = Ring.mul (Ring.mul v (Ring.mul t₁ t₂)) (Ring.mul u (Ring.mul s₂ a₁)) := by ac_rfl
          _ = Ring.mul (Ring.mul v (Ring.mul t₁ t₂)) (Ring.mul u (Ring.mul s₁ a₂)) := by rw [h1]
          _ = Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₁ t₁) (Ring.mul t₂ a₂)) := by ac_rfl
      have p2 : Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₂ t₂) (Ring.mul s₁ b₁))
          = Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₁ t₁) (Ring.mul s₂ b₂)) := by
        calc Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₂ t₂) (Ring.mul s₁ b₁))
            = Ring.mul (Ring.mul u (Ring.mul s₁ s₂)) (Ring.mul v (Ring.mul t₂ b₁)) := by ac_rfl
          _ = Ring.mul (Ring.mul u (Ring.mul s₁ s₂)) (Ring.mul v (Ring.mul t₁ b₂)) := by rw [h2]
          _ = Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₁ t₁) (Ring.mul s₂ b₂)) := by ac_rfl
      rw [p1, p2])
  zero := mkLoc S Ring.zero Ring.one S.one_mem
  neg := Quotient.lift (fun p => mkLoc S (Ring.neg p.num) p.den p.den_mem) fun p q ⟨u, hu, h⟩ => by
    apply Quotient.sound
    refine ⟨u, hu, ?_⟩
    rw [prop_ring_mul_neg, prop_ring_mul_neg, prop_ring_mul_neg, prop_ring_mul_neg, h]
  mul := Quotient.lift₂
    (fun p q => mkLoc S (Ring.mul p.num q.num) (Ring.mul p.den q.den) (S.mul_mem p.den_mem q.den_mem))
    (by
      rintro ⟨a₁, s₁, _⟩ ⟨b₁, t₁, _⟩ ⟨a₂, s₂, _⟩ ⟨b₂, t₂, _⟩ ⟨u, hu, h1⟩ ⟨v, hv, h2⟩
      apply Quotient.sound
      dsimp only at h1 h2 ⊢
      refine ⟨Ring.mul u v, S.mul_mem hu hv, ?_⟩
      calc
        Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₂ t₂) (Ring.mul a₁ b₁))
            = Ring.mul (Ring.mul u (Ring.mul s₂ a₁)) (Ring.mul v (Ring.mul t₂ b₁)) := by ac_rfl
        _ = Ring.mul (Ring.mul u (Ring.mul s₁ a₂)) (Ring.mul v (Ring.mul t₁ b₂)) := by rw [h1, h2]
        _ = Ring.mul (Ring.mul u v) (Ring.mul (Ring.mul s₁ t₁) (Ring.mul a₂ b₂)) := by ac_rfl)
  one := mkLoc S Ring.one Ring.one S.one_mem
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    dsimp only
    simp only [Ring.one_mul, Ring.left_distrib]
    ac_rfl
  zero_add a := Quotient.inductionOn a fun p => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    simp only [Ring.one_mul, prop_ring_mul_zero, Ring.zero_add]
  add_zero a := Quotient.inductionOn a fun p => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    simp only [Ring.one_mul, Ring.mul_one, prop_ring_mul_zero, Ring.add_zero]
  neg_add a := Quotient.inductionOn a fun p => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    rw [Ring.one_mul, Ring.one_mul, prop_ring_mul_zero, prop_ring_mul_neg, Ring.neg_add, prop_ring_mul_zero]
  add_neg a := Quotient.inductionOn a fun p => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    rw [Ring.one_mul, Ring.one_mul, prop_ring_mul_zero, prop_ring_mul_neg, Ring.add_neg, prop_ring_mul_zero]
  add_comm a b := Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    dsimp only; rw [Ring.one_mul, Ring.one_mul]; congr 1
    · rw [CommRing.mul_comm p.den q.den]
    · exact Ring.add_comm _ _
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by dsimp only; ac_rfl⟩
  one_mul a := Quotient.inductionOn a fun p => by
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by simp only [Ring.one_mul]⟩
  mul_one a := Quotient.inductionOn a fun p => by
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by simp only [Ring.one_mul, Ring.mul_one]⟩
  left_distrib a b c := Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    dsimp only
    simp only [Ring.one_mul, Ring.left_distrib]
    ac_rfl
  right_distrib a b c := Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    refine ⟨Ring.one, S.one_mem, ?_⟩
    dsimp only
    simp only [Ring.one_mul, Ring.left_distrib, Ring.right_distrib]
    ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by dsimp only; ac_rfl⟩

/-- 自然な局所化写像 `ι : R → S⁻¹R`。 -/
def locMap {R : Type u} [CommRing R] (S : MulClosed R) : RingHom R (Loc R S) where
  toFun r := mkLoc S r Ring.one S.one_mem
  map_one := rfl
  map_zero := rfl
  map_add a b := by
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by simp only [Ring.one_mul, Ring.mul_one]⟩
  map_mul a b := by
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by simp only [Ring.one_mul, Ring.mul_one]⟩
-- @end:v2-c01-s05-thm-localization-ring

-- =========================================================================
-- 1.5.2 局所化の普遍性
-- =========================================================================

-- @begin:v2-c01-s05-thm-localization-univ
theorem thm_localization_univ {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (S : MulClosed R) (f : RingHom R T)
    (hunit : ∀ s, S.carrier s → ∃ v : T, Ring.mul (f.toFun s) v = Ring.one) :
    ∃ g : RingHom (Loc R S) T,
      (∀ r : R, g.toFun (locMap S |>.toFun r) = f.toFun r) ∧
      (∀ g' : RingHom (Loc R S) T, (∀ r : R, g'.toFun (locMap S |>.toFun r) = f.toFun r) → g' = g) := by
  let invOf : ∀ s : R, S.carrier s → T := fun s hs => Classical.choose (hunit s hs)
  have hinv_spec : ∀ s hs, Ring.mul (f.toFun s) (invOf s hs) = Ring.one :=
    fun s hs => Classical.choose_spec (hunit s hs)
  have inv_mul : ∀ s hs, Ring.mul (invOf s hs) (f.toFun s) = Ring.one := by
    intro s hs; rw [CommRing.mul_comm]; exact hinv_spec s hs
  have inv_unique : ∀ s hs v, Ring.mul (f.toFun s) v = Ring.one → v = invOf s hs := by
    intro s hs v hv
    calc v = Ring.mul Ring.one v := (Ring.one_mul v).symm
      _ = Ring.mul (Ring.mul (invOf s hs) (f.toFun s)) v := by rw [inv_mul s hs]
      _ = Ring.mul (invOf s hs) (Ring.mul (f.toFun s) v) := Ring.mul_assoc _ _ _
      _ = Ring.mul (invOf s hs) Ring.one := by rw [hv]
      _ = invOf s hs := Ring.mul_one _
  have inv_mul_s : ∀ s t hs ht,
      invOf (Ring.mul s t) (S.mul_mem hs ht) = Ring.mul (invOf s hs) (invOf t ht) := by
    intro s t hs ht
    symm
    apply inv_unique (Ring.mul s t) (S.mul_mem hs ht)
    rw [f.map_mul, loc_ac_mul, hinv_spec s hs, hinv_spec t ht, Ring.one_mul]
  let gFun : Loc R S → T := Quotient.lift (fun p => Ring.mul (f.toFun p.num) (invOf p.den p.den_mem)) (by
    rintro ⟨a, s, hs⟩ ⟨b, t, ht⟩ ⟨u, hu, heq⟩
    have hf : Ring.mul (f.toFun u) (Ring.mul (f.toFun t) (f.toFun a))
        = Ring.mul (f.toFun u) (Ring.mul (f.toFun s) (f.toFun b)) := by
      simpa only [f.map_mul] using congrArg f.toFun heq
    have hta : Ring.mul (f.toFun t) (f.toFun a) = Ring.mul (f.toFun s) (f.toFun b) := by
      calc Ring.mul (f.toFun t) (f.toFun a)
          = Ring.mul Ring.one _ := (Ring.one_mul _).symm
        _ = Ring.mul (Ring.mul (invOf u hu) (f.toFun u)) _ := by rw [inv_mul u hu]
        _ = Ring.mul (invOf u hu) (Ring.mul (f.toFun u) _) := Ring.mul_assoc _ _ _
        _ = Ring.mul (invOf u hu) (Ring.mul (f.toFun u) (Ring.mul (f.toFun s) (f.toFun b))) := by rw [hf]
        _ = Ring.mul (Ring.mul (invOf u hu) (f.toFun u)) _ := (Ring.mul_assoc _ _ _).symm
        _ = Ring.mul Ring.one _ := by rw [inv_mul u hu]
        _ = Ring.mul (f.toFun s) (f.toFun b) := Ring.one_mul _
    calc Ring.mul (f.toFun a) (invOf s hs)
        = Ring.mul (Ring.mul (f.toFun a) (invOf s hs)) Ring.one := (Ring.mul_one _).symm
      _ = Ring.mul (Ring.mul (f.toFun a) (invOf s hs)) (Ring.mul (f.toFun t) (invOf t ht)) := by rw [hinv_spec t ht]
      _ = Ring.mul (Ring.mul (f.toFun t) (f.toFun a)) (Ring.mul (invOf s hs) (invOf t ht)) := by ac_rfl
      _ = Ring.mul (Ring.mul (f.toFun s) (f.toFun b)) (Ring.mul (invOf s hs) (invOf t ht)) := by rw [hta]
      _ = Ring.mul (Ring.mul (f.toFun s) (invOf s hs)) (Ring.mul (f.toFun b) (invOf t ht)) := by ac_rfl
      _ = Ring.mul (f.toFun b) (invOf t ht) := by rw [hinv_spec s hs, Ring.one_mul])
  have hinv1 : invOf Ring.one S.one_mem = Ring.one := by
    symm; apply inv_unique Ring.one S.one_mem; rw [f.map_one, Ring.one_mul]
  let g : RingHom (Loc R S) T := {
    toFun := gFun
    map_one := by show Ring.mul (f.toFun Ring.one) (invOf Ring.one S.one_mem) = Ring.one; rw [f.map_one, hinv1, Ring.one_mul]
    map_zero := by show Ring.mul (f.toFun Ring.zero) (invOf Ring.one S.one_mem) = Ring.zero; rw [f.map_zero, prop_ring_zero_mul]
    map_add a b := Quotient.inductionOn₂ a b fun ⟨x, s, hs⟩ ⟨y, t, ht⟩ => by
      show Ring.mul (f.toFun (Ring.add (Ring.mul t x) (Ring.mul s y))) (invOf (Ring.mul s t) (S.mul_mem hs ht))
          = Ring.add (Ring.mul (f.toFun x) (invOf s hs)) (Ring.mul (f.toFun y) (invOf t ht))
      rw [f.map_add, f.map_mul, f.map_mul, Ring.right_distrib, inv_mul_s s t hs ht]
      congr 1
      · calc Ring.mul (Ring.mul (f.toFun t) (f.toFun x)) (Ring.mul (invOf s hs) (invOf t ht))
            = Ring.mul (Ring.mul (f.toFun t) (invOf t ht)) (Ring.mul (f.toFun x) (invOf s hs)) := by ac_rfl
          _ = Ring.mul (f.toFun x) (invOf s hs) := by rw [hinv_spec t ht, Ring.one_mul]
      · calc Ring.mul (Ring.mul (f.toFun s) (f.toFun y)) (Ring.mul (invOf s hs) (invOf t ht))
            = Ring.mul (Ring.mul (f.toFun s) (invOf s hs)) (Ring.mul (f.toFun y) (invOf t ht)) := by ac_rfl
          _ = Ring.mul (f.toFun y) (invOf t ht) := by rw [hinv_spec s hs, Ring.one_mul]
    map_mul a b := Quotient.inductionOn₂ a b fun ⟨x, s, hs⟩ ⟨y, t, ht⟩ => by
      show Ring.mul (f.toFun (Ring.mul x y)) (invOf (Ring.mul s t) (S.mul_mem hs ht))
          = Ring.mul (Ring.mul (f.toFun x) (invOf s hs)) (Ring.mul (f.toFun y) (invOf t ht))
      rw [f.map_mul, inv_mul_s s t hs ht, loc_ac_mul]
  }
  refine ⟨g, fun r => ?_, ?_⟩
  · show Ring.mul (f.toFun r) (invOf Ring.one S.one_mem) = f.toFun r
    rw [hinv1, Ring.mul_one]
  · intro g' hg'
    apply RingHom.ext
    intro q
    refine Quotient.inductionOn q fun ⟨a, s, hs⟩ => ?_
    have hsplit : mkLoc S a s hs = Ring.mul (locMap S |>.toFun a) (mkLoc S Ring.one s hs) := by
      apply Quotient.sound
      exact ⟨Ring.one, S.one_mem, by simp only [Ring.one_mul, Ring.mul_one]⟩
    have hs_inv : Ring.mul (g'.toFun (locMap S |>.toFun s)) (g'.toFun (mkLoc S Ring.one s hs)) = Ring.one := by
      rw [← g'.map_mul]
      have h1 : Ring.mul (locMap S |>.toFun s) (mkLoc S Ring.one s hs) = Ring.one := by
        apply Quotient.sound
        exact ⟨Ring.one, S.one_mem, by simp only [Ring.one_mul, Ring.mul_one]⟩
      rw [h1, g'.map_one]
    rw [hg' s] at hs_inv
    change g'.toFun (mkLoc S a s hs) = g.toFun (mkLoc S a s hs)
    have hgt : g.toFun (mkLoc S a s hs) = Ring.mul (f.toFun a) (invOf s hs) := rfl
    rw [hgt, hsplit, g'.map_mul, hg' a, inv_unique s hs _ hs_inv]
-- @end:v2-c01-s05-thm-localization-univ

-- =========================================================================
-- 1.5.3 整域の商体 Frac(R)
-- =========================================================================

/-- 整域の非零元全体からなる乗法閉集合。 -/
def nonZeroSet (R : Type u) [IntegralDomain R] : MulClosed R where
  carrier r := r ≠ Ring.zero
  one_mem := IntegralDomain.one_ne_zero
  mul_mem ha hb hab := by
    cases IntegralDomain.mul_eq_zero _ _ hab with
    | inl h => exact ha h
    | inr h => exact hb h

-- @begin:v2-c01-s05-thm-frac-field
theorem thm_frac_is_field {R : Type u} [IntegralDomain R] :
    ((Ring.one : Loc R (nonZeroSet R)) ≠ Ring.zero) ∧
    (∀ x : Loc R (nonZeroSet R), x ≠ Ring.zero →
      ∃ y : Loc R (nonZeroSet R), Ring.mul x y = Ring.one) ∧
    (∀ a b : R, (locMap (nonZeroSet R)).toFun a = (locMap (nonZeroSet R)).toFun b → a = b) := by
  let S := nonZeroSet R
  have cancel : ∀ u a b : R, u ≠ Ring.zero → Ring.mul u a = Ring.mul u b → a = b := by
    intro u a b hu heq
    have hsub : Ring.mul u (Ring.add a (Ring.neg b)) = Ring.zero := by
      rw [Ring.left_distrib, prop_ring_mul_neg, heq, Ring.add_neg]
    cases IntegralDomain.mul_eq_zero _ _ hsub with
    | inl h => exact False.elim (hu h)
    | inr h =>
      calc a = Ring.add a Ring.zero := (Ring.add_zero a).symm
        _ = Ring.add a (Ring.add (Ring.neg b) b) := by rw [Ring.neg_add]
        _ = Ring.add (Ring.add a (Ring.neg b)) b := (Ring.add_assoc _ _ _).symm
        _ = b := by rw [h, Ring.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    obtain ⟨u, hu, heq⟩ := Quotient.exact (s := locSetoid S) h1
    dsimp only at heq
    rw [Ring.one_mul, Ring.mul_one, Ring.one_mul, prop_ring_mul_zero] at heq
    exact hu heq
  · intro x hx
    refine Quotient.inductionOn x (fun ⟨a, s, hs⟩ hne => ?_) hx
    have ha : a ≠ Ring.zero := fun ha0 => by
      apply hne
      apply Quotient.sound
      exact ⟨Ring.one, S.one_mem, by dsimp only; rw [ha0, Ring.one_mul, Ring.one_mul, prop_ring_mul_zero, prop_ring_mul_zero]⟩
    refine ⟨mkLoc S s a ha, ?_⟩
    apply Quotient.sound
    exact ⟨Ring.one, S.one_mem, by dsimp only; rw [Ring.mul_one, Ring.one_mul, CommRing.mul_comm a s, Ring.one_mul]⟩
  · intro a b hab
    obtain ⟨u, hu, heq⟩ := Quotient.exact (s := locSetoid S) hab
    simp only [Ring.one_mul] at heq
    exact cancel u a b hu heq
-- @end:v2-c01-s05-thm-frac-field

end MathTextbook.Vol2.Ch01.Localization
