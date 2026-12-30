import MathTextbook.Vol1.Ch01_Sec03_AxiomOfChoice
import MathTextbook.Vol2.Ch01_Sec02_QuotientCRT

/-
  MathTextbook — 第2巻 第1章 1.4「素イデアル・極大イデアル」
  P 素 ⟺ R/P 整域、M 極大 ⟺ R/M 体、極大イデアルは素＋クルルの定理の形式証明。
-/

namespace MathTextbook.Vol2.Ch01.PrimeMaximal

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal
open MathTextbook.Vol2.Ch01.QuotientCRT

universe u

/-- 真イデアル（`1 ∉ I`）。 -/
def IsProper {R : Type u} [CommRing R] (I : Ideal R) : Prop :=
  ¬ I.carrier Ring.one

/-- 素イデアル。 -/
def IsPrime {R : Type u} [CommRing R] (P : Ideal R) : Prop :=
  IsProper P ∧ ∀ a b, P.carrier (Ring.mul a b) → P.carrier a ∨ P.carrier b

/-- 極大イデアル。 -/
def IsMaximalIdeal {R : Type u} [CommRing R] (M : Ideal R) : Prop :=
  IsProper M ∧ ∀ I : Ideal R, IsProper I → (∀ x, M.carrier x → I.carrier x) →
    (∀ x, I.carrier x → M.carrier x)

/-- 可換環 `R` のイデアル `I` による商環は可換環。 -/
instance quotCommRingInst {R : Type u} [CommRing R] (I : Ideal R) : CommRing (QuotRing I) where
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => congrArg (mkQ I) (CommRing.mul_comm x y)

private theorem mkQ_eq_zero_iff {R : Type u} [Ring R] (I : Ideal R) (a : R) :
    mkQ I a = Ring.zero ↔ I.carrier a := by
  constructor
  · intro h
    have hrel := Quotient.exact (s := idealSetoid I) h
    have hz : Ring.neg (Ring.zero : R) = Ring.zero := by
      calc Ring.neg Ring.zero = Ring.add Ring.zero (Ring.neg Ring.zero) := (Ring.zero_add _).symm
        _ = Ring.zero := Ring.add_neg Ring.zero
    change I.carrier (Ring.add a (Ring.neg Ring.zero)) at hrel
    rw [hz, Ring.add_zero] at hrel
    exact hrel
  · intro ha
    apply Quotient.sound
    change I.carrier (Ring.add a (Ring.neg Ring.zero))
    have hz : Ring.neg (Ring.zero : R) = Ring.zero := by
      calc Ring.neg Ring.zero = Ring.add Ring.zero (Ring.neg Ring.zero) := (Ring.zero_add _).symm
        _ = Ring.zero := Ring.add_neg Ring.zero
    rw [hz, Ring.add_zero]
    exact ha

-- =========================================================================
-- 1.4.1 素イデアル ⟺ 商環が整域
-- =========================================================================

-- @begin:v2-c01-s04-thm-prime-iff-domain
theorem thm_prime_iff_quot_domain {R : Type u} [CommRing R] (P : Ideal R) :
    IsPrime P ↔
    ((Ring.one : QuotRing P) ≠ Ring.zero ∧
     ∀ x y : QuotRing P, Ring.mul x y = Ring.zero → x = Ring.zero ∨ y = Ring.zero) := by
  constructor
  · rintro ⟨hprop, hmul⟩
    refine ⟨fun h1 => hprop ((mkQ_eq_zero_iff P Ring.one).mp h1), ?_⟩
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
    have habP : P.carrier (Ring.mul a b) := (mkQ_eq_zero_iff P (Ring.mul a b)).mp hab
    cases hmul a b habP with
    | inl ha => exact Or.inl ((mkQ_eq_zero_iff P a).mpr ha)
    | inr hb => exact Or.inr ((mkQ_eq_zero_iff P b).mpr hb)
  · rintro ⟨hone, hdom⟩
    refine ⟨fun h1 => hone ((mkQ_eq_zero_iff P Ring.one).mpr h1), ?_⟩
    intro a b hab
    have hq : Ring.mul (mkQ P a) (mkQ P b) = Ring.zero := (mkQ_eq_zero_iff P (Ring.mul a b)).mpr hab
    cases hdom (mkQ P a) (mkQ P b) hq with
    | inl ha => exact Or.inl ((mkQ_eq_zero_iff P a).mp ha)
    | inr hb => exact Or.inr ((mkQ_eq_zero_iff P b).mp hb)
-- @end:v2-c01-s04-thm-prime-iff-domain

-- =========================================================================
-- 1.4.2 極大イデアル ⟺ 商環が体
-- =========================================================================

/-- `M` と元 `a` で生成されるイデアル `M + (a)`。 -/
def addPrincipal {R : Type u} [CommRing R] (M : Ideal R) (a : R) : Ideal R where
  carrier x := ∃ m r : R, M.carrier m ∧ x = Ring.add m (Ring.mul r a)
  zero_mem := ⟨Ring.zero, Ring.zero, M.zero_mem, by rw [prop_ring_zero_mul, Ring.add_zero]⟩
  add_mem := by
    rintro _ _ ⟨m₁, r₁, hm₁, rfl⟩ ⟨m₂, r₂, hm₂, rfl⟩
    refine ⟨Ring.add m₁ m₂, Ring.add r₁ r₂, M.add_mem hm₁ hm₂, ?_⟩
    rw [Ring.right_distrib]
    calc
      Ring.add (Ring.add m₁ (Ring.mul r₁ a)) (Ring.add m₂ (Ring.mul r₂ a))
          = Ring.add m₁ (Ring.add (Ring.mul r₁ a) (Ring.add m₂ (Ring.mul r₂ a))) := Ring.add_assoc _ _ _
      _ = Ring.add m₁ (Ring.add (Ring.add (Ring.mul r₁ a) m₂) (Ring.mul r₂ a)) := by rw [← Ring.add_assoc (Ring.mul r₁ a)]
      _ = Ring.add m₁ (Ring.add (Ring.add m₂ (Ring.mul r₁ a)) (Ring.mul r₂ a)) := by rw [Ring.add_comm (Ring.mul r₁ a) m₂]
      _ = Ring.add m₁ (Ring.add m₂ (Ring.add (Ring.mul r₁ a) (Ring.mul r₂ a))) := by rw [Ring.add_assoc m₂]
      _ = Ring.add (Ring.add m₁ m₂) (Ring.add (Ring.mul r₁ a) (Ring.mul r₂ a)) := (Ring.add_assoc _ _ _).symm
  neg_mem := by
    rintro _ ⟨m, r, hm, rfl⟩
    refine ⟨Ring.neg m, Ring.neg r, M.neg_mem hm, ?_⟩
    rw [prop_ring_neg_mul]
    have hsum : Ring.add (Ring.add m (Ring.mul r a)) (Ring.add (Ring.neg m) (Ring.neg (Ring.mul r a))) = Ring.zero := by
      calc
        _ = Ring.add m (Ring.add (Ring.mul r a) (Ring.add (Ring.neg m) (Ring.neg (Ring.mul r a)))) := Ring.add_assoc _ _ _
        _ = Ring.add m (Ring.add (Ring.add (Ring.mul r a) (Ring.neg m)) (Ring.neg (Ring.mul r a))) := by rw [← Ring.add_assoc (Ring.mul r a)]
        _ = Ring.add m (Ring.add (Ring.add (Ring.neg m) (Ring.mul r a)) (Ring.neg (Ring.mul r a))) := by rw [Ring.add_comm (Ring.mul r a) (Ring.neg m)]
        _ = Ring.add m (Ring.add (Ring.neg m) (Ring.add (Ring.mul r a) (Ring.neg (Ring.mul r a)))) := by rw [Ring.add_assoc (Ring.neg m)]
        _ = Ring.add m (Ring.neg m) := by rw [Ring.add_neg, Ring.add_zero]
        _ = Ring.zero := Ring.add_neg m
    calc
      Ring.neg (Ring.add m (Ring.mul r a))
          = Ring.add (Ring.neg (Ring.add m (Ring.mul r a))) Ring.zero := (Ring.add_zero _).symm
      _ = Ring.add (Ring.neg (Ring.add m (Ring.mul r a)))
            (Ring.add (Ring.add m (Ring.mul r a)) (Ring.add (Ring.neg m) (Ring.neg (Ring.mul r a)))) := by rw [hsum]
      _ = Ring.add (Ring.add (Ring.neg (Ring.add m (Ring.mul r a))) (Ring.add m (Ring.mul r a)))
            (Ring.add (Ring.neg m) (Ring.neg (Ring.mul r a))) := (Ring.add_assoc _ _ _).symm
      _ = Ring.add (Ring.neg m) (Ring.neg (Ring.mul r a)) := by rw [Ring.neg_add, Ring.zero_add]
  mul_left_mem s := by
    rintro _ ⟨m, r, hm, rfl⟩
    exact ⟨Ring.mul s m, Ring.mul s r, M.mul_left_mem s hm, by rw [Ring.left_distrib, Ring.mul_assoc]⟩
  mul_right_mem {x} s hx := by
    obtain ⟨m, r, hm, rfl⟩ := hx
    refine ⟨Ring.mul m s, Ring.mul r s, M.mul_right_mem s hm, ?_⟩
    rw [Ring.right_distrib, Ring.mul_assoc, CommRing.mul_comm a s, ← Ring.mul_assoc]

-- @begin:v2-c01-s04-thm-max-iff-field
theorem thm_max_iff_quot_field {R : Type u} [CommRing R] (M : Ideal R) :
    IsMaximalIdeal M ↔
    ((Ring.one : QuotRing M) ≠ Ring.zero ∧
     ∀ x : QuotRing M, x ≠ Ring.zero → ∃ y : QuotRing M, Ring.mul x y = Ring.one) := by
  constructor
  · rintro ⟨hprop, hmax⟩
    refine ⟨fun h1 => hprop ((mkQ_eq_zero_iff M Ring.one).mp h1), ?_⟩
    intro x hx
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    have haM : ¬ M.carrier a := fun h => ha ((mkQ_eq_zero_iff M a).mpr h)
    let J := addPrincipal M a
    have hMsubJ : ∀ z, M.carrier z → J.carrier z := fun z hz =>
      ⟨z, Ring.zero, hz, by rw [prop_ring_zero_mul, Ring.add_zero]⟩
    have haJ : J.carrier a := ⟨Ring.zero, Ring.one, M.zero_mem, by rw [Ring.zero_add, Ring.one_mul]⟩
    have h1J : J.carrier Ring.one :=
      Classical.byContradiction fun h1not =>
        haM (hmax J h1not hMsubJ a haJ)
    obtain ⟨m, r, hm, hmr⟩ := h1J
    refine ⟨mkQ M r, ?_⟩
    apply Quotient.sound
    show M.carrier (Ring.add (Ring.mul a r) (Ring.neg Ring.one))
    have heq : Ring.add (Ring.mul a r) (Ring.neg Ring.one) = Ring.neg m := by
      rw [CommRing.mul_comm a r, hmr]
      have hneg : Ring.add (Ring.add m (Ring.mul r a)) (Ring.neg (Ring.mul r a)) = m := by
        rw [Ring.add_assoc, Ring.add_neg, Ring.add_zero]
      have hsum : Ring.add (Ring.mul r a) (Ring.neg (Ring.add m (Ring.mul r a))) = Ring.neg m := by
        have h1 : Ring.add m (Ring.add (Ring.mul r a) (Ring.neg (Ring.add m (Ring.mul r a)))) = Ring.zero := by
          rw [← Ring.add_assoc, Ring.add_neg]
        calc
          Ring.add (Ring.mul r a) (Ring.neg (Ring.add m (Ring.mul r a)))
              = Ring.add Ring.zero _ := (Ring.zero_add _).symm
          _ = Ring.add (Ring.add (Ring.neg m) m) _ := by rw [Ring.neg_add]
          _ = Ring.add (Ring.neg m) (Ring.add m _) := Ring.add_assoc _ _ _
          _ = Ring.add (Ring.neg m) Ring.zero := by rw [h1]
          _ = Ring.neg m := Ring.add_zero _
      exact hsum
    rw [heq]
    exact M.neg_mem hm
  · rintro ⟨hone, hinv⟩
    refine ⟨fun h1 => hone ((mkQ_eq_zero_iff M Ring.one).mpr h1), ?_⟩
    intro I hIprop hMsubI x hxI
    apply Classical.byContradiction
    intro hxM
    have hqx : mkQ M x ≠ Ring.zero := fun h => hxM ((mkQ_eq_zero_iff M x).mp h)
    obtain ⟨y, hy⟩ := hinv (mkQ M x) hqx
    refine Quotient.inductionOn y (fun r hr => ?_) hy
    have hdiff : M.carrier (Ring.add (Ring.mul x r) (Ring.neg Ring.one)) :=
      Quotient.exact (s := idealSetoid M) hr
    have h1I : I.carrier Ring.one := by
      have hsub := I.add_mem (I.mul_right_mem r hxI) (I.neg_mem (hMsubI _ hdiff))
      have heq : Ring.add (Ring.mul x r) (Ring.neg (Ring.add (Ring.mul x r) (Ring.neg Ring.one))) = Ring.one := by
        let t := Ring.mul x r
        have hsum : Ring.add (Ring.add t (Ring.neg Ring.one)) (Ring.neg (Ring.add t (Ring.neg Ring.one))) = Ring.zero :=
          Ring.add_neg _
        calc
          Ring.add t (Ring.neg (Ring.add t (Ring.neg Ring.one)))
              = Ring.add (Ring.add t (Ring.neg (Ring.add t (Ring.neg Ring.one)))) Ring.zero := (Ring.add_zero _).symm
          _ = Ring.add (Ring.add t (Ring.neg (Ring.add t (Ring.neg Ring.one))))
                (Ring.add (Ring.neg Ring.one) Ring.one) := by rw [Ring.neg_add]
          _ = Ring.add (Ring.add (Ring.add t (Ring.neg (Ring.add t (Ring.neg Ring.one))))
                (Ring.neg Ring.one)) Ring.one := (Ring.add_assoc _ _ _).symm
          _ = Ring.add (Ring.add (Ring.add t (Ring.neg Ring.one))
                (Ring.neg (Ring.add t (Ring.neg Ring.one)))) Ring.one := by
              congr 1
              rw [Ring.add_assoc, Ring.add_comm (Ring.neg (Ring.add t (Ring.neg Ring.one))) (Ring.neg Ring.one),
                  ← Ring.add_assoc]
          _ = Ring.add Ring.zero Ring.one := by rw [hsum]
          _ = Ring.one := Ring.zero_add _
      rwa [heq] at hsub
    exact hIprop h1I
-- @end:v2-c01-s04-thm-max-iff-field

-- =========================================================================
-- 1.4.3 極大イデアルは素イデアル ＋ クルルの定理（極大イデアルの存在）
-- =========================================================================

-- @begin:v2-c01-s04-cor-max-is-prime
theorem cor_max_is_prime {R : Type u} [CommRing R] (M : Ideal R) :
    IsMaximalIdeal M → IsPrime M := by
  intro hmax
  obtain ⟨hone, hinv⟩ := (thm_max_iff_quot_field M).mp hmax
  apply (thm_prime_iff_quot_domain M).mpr
  refine ⟨hone, ?_⟩
  intro x y hxy
  cases Classical.em (x = Ring.zero) with
  | inl hx => exact Or.inl hx
  | inr hx =>
    right
    obtain ⟨z, hz⟩ := hinv x hx
    calc
      y = Ring.mul Ring.one y := (Ring.one_mul y).symm
      _ = Ring.mul (Ring.mul z x) y := by rw [CommRing.mul_comm z x, hz]
      _ = Ring.mul z (Ring.mul x y) := Ring.mul_assoc _ _ _
      _ = Ring.mul z Ring.zero := by rw [hxy]
      _ = Ring.zero := prop_ring_mul_zero z

/-- クルルの定理：真イデアル `I` を含む極大イデアルが存在する（ツォルンの補題の応用）。 -/
theorem thm_krull_exists_maximal {R : Type u} [CommRing R] (I : Ideal R) (hI : IsProper I) :
    ∃ M : Ideal R, IsMaximalIdeal M ∧ (∀ x, I.carrier x → M.carrier x) := by
  let P := { J : Ideal R // IsProper J ∧ ∀ x, I.carrier x → J.carrier x }
  let le : P → P → Prop := fun A B => ∀ x, A.val.carrier x → B.val.carrier x
  have hpo : PartialOrderRel le := {
    refl := fun _ _ h => h
    antisymm := fun A B hAB hBA => by
      apply Subtype.ext
      cases A with | mk ja ha => cases B with | mk jb hb =>
      cases ja; cases jb; congr; funext x; exact propext ⟨hAB x, hBA x⟩
    trans := fun _ _ _ h1 h2 x hx => h2 x (h1 x hx)
  }
  have hchain : ∀ C : MathTextbook.Vol1.Ch01.Set P, IsChain le C → ∃ u : P, IsUpperBound le C u := by
    intro C hC
    let U : Ideal R := {
      carrier := fun x => I.carrier x ∨ ∃ J : P, C J ∧ J.val.carrier x
      zero_mem := Or.inl I.zero_mem
      add_mem := by
        intro a b ha hb
        rcases ha with haI | ⟨A, hAC, haA⟩ <;> rcases hb with hbI | ⟨B, hBC, hbB⟩
        · exact Or.inl (I.add_mem haI hbI)
        · exact Or.inr ⟨B, hBC, B.val.add_mem (B.property.2 a haI) hbB⟩
        · exact Or.inr ⟨A, hAC, A.val.add_mem haA (A.property.2 b hbI)⟩
        · cases hC A B hAC hBC with
          | inl hAB => exact Or.inr ⟨B, hBC, B.val.add_mem (hAB a haA) hbB⟩
          | inr hBA => exact Or.inr ⟨A, hAC, A.val.add_mem haA (hBA b hbB)⟩
      neg_mem := by
        intro a ha
        rcases ha with haI | ⟨A, hAC, haA⟩
        · exact Or.inl (I.neg_mem haI)
        · exact Or.inr ⟨A, hAC, A.val.neg_mem haA⟩
      mul_left_mem := by
        intro r a ha
        rcases ha with haI | ⟨A, hAC, haA⟩
        · exact Or.inl (I.mul_left_mem r haI)
        · exact Or.inr ⟨A, hAC, A.val.mul_left_mem r haA⟩
      mul_right_mem := by
        intro a r ha
        rcases ha with haI | ⟨A, hAC, haA⟩
        · exact Or.inl (I.mul_right_mem r haI)
        · exact Or.inr ⟨A, hAC, A.val.mul_right_mem r haA⟩
    }
    have hUprop : IsProper U := by
      rintro (h1I | ⟨A, _, h1A⟩)
      · exact hI h1I
      · exact A.property.1 h1A
    refine ⟨⟨U, hUprop, fun x hx => Or.inl hx⟩, fun A hAC x hx => Or.inr ⟨A, hAC, hx⟩⟩
  obtain ⟨⟨M, hMprop, hIM⟩, hMmax⟩ := thm_zorn_lemma le hpo hchain
  refine ⟨M, ⟨hMprop, ?_⟩, hIM⟩
  intro J hJprop hMJ
  have hIJ : ∀ x, I.carrier x → J.carrier x := fun x hx => hMJ x (hIM x hx)
  have heq : (⟨J, hJprop, hIJ⟩ : P) = ⟨M, hMprop, hIM⟩ := hMmax ⟨J, hJprop, hIJ⟩ hMJ
  have hval : J = M := congrArg Subtype.val heq
  intro x hx
  rwa [hval] at hx
-- @end:v2-c01-s04-cor-max-is-prime

end MathTextbook.Vol2.Ch01.PrimeMaximal
