import MathTextbook.Vol1.Ch01_Sec01_SetsLogic

/-
  MathTextbook — 第1巻 第1章 1.3「選択公理とツォルンの補題」
  全射の右逆写像・ツォルンの補題（Lewin の構成的集合族による証明）・
  ハウスドルフの極大原理の形式証明。
-/

namespace MathTextbook.Vol1.Ch01

universe u v

/-- 2 項関係 `le` が半順序であることを表す構造体。 -/
structure PartialOrderRel {P : Type u} (le : P → P → Prop) : Prop where
  refl : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  trans : ∀ x y z, le x y → le y z → le x z

/-- 半順序集合の部分集合 `C` が鎖（全順序部分集合）であること。 -/
def IsChain {P : Type u} (le : P → P → Prop) (C : Set P) : Prop :=
  ∀ x y, C x → C y → le x y ∨ le y x

/-- `u` が部分集合 `C` の上界であること。 -/
def IsUpperBound {P : Type u} (le : P → P → Prop) (C : Set P) (u : P) : Prop :=
  ∀ x, C x → le x u

/-- `m` が極大元であること。 -/
def IsMaximal {P : Type u} (le : P → P → Prop) (m : P) : Prop :=
  ∀ x, le m x → x = m

-- =========================================================================
-- 1.3.1 選択公理と全射の切断
-- =========================================================================

-- @begin:v1-c01-s03-prop-surj-right-inv
theorem prop_surj_exists_right_inv {X : Type u} {Y : Type v} (f : X → Y) :
    Surjective f → ∃ s : Y → X, ∀ y, f (s y) = y := by
  intro hsurj
  exact ⟨fun y => Classical.choose (hsurj y), fun y => Classical.choose_spec (hsurj y)⟩

theorem prop_right_inv_implies_surj {X : Type u} {Y : Type v} (f : X → Y) :
    (∃ s : Y → X, ∀ y, f (s y) = y) → Surjective f := by
  rintro ⟨s, hs⟩ y
  exact ⟨s y, hs y⟩

theorem prop_choice_family {I : Type u} {F : I → Type v} :
    (∀ i : I, Nonempty (F i)) → Nonempty (∀ i : I, F i) := by
  intro h
  exact ⟨fun i => Classical.choice (h i)⟩
-- @end:v1-c01-s03-prop-surj-right-inv

-- =========================================================================
-- 1.3.3 ツォルンの補題（Lewin の証明）
-- =========================================================================

-- @begin:v1-c01-s03-thm-zorn
theorem thm_zorn_lemma {P : Type u} (le : P → P → Prop) (hpo : PartialOrderRel le)
    (hchain : ∀ C : Set P, IsChain le C → ∃ u : P, IsUpperBound le C u) :
    ∃ m : P, IsMaximal le m := by
  let lt : P → P → Prop := fun x y => le x y ∧ x ≠ y
  have lt_irrefl : ∀ x, ¬ lt x x := fun _ ⟨_, hne⟩ => hne rfl
  have lt_trans : ∀ x y z, lt x y → lt y z → lt x z := fun x y z ⟨hxy, hne1⟩ ⟨hyz, _⟩ =>
    ⟨hpo.trans x y z hxy hyz, fun hxz => hne1 (hpo.antisymm x y hxy (hxz ▸ hyz))⟩
  have lt_of_le_lt : ∀ x y z, le x y → lt y z → lt x z := fun x y z hxy ⟨hyz, hne⟩ =>
    ⟨hpo.trans x y z hxy hyz, fun hxz => hne (hpo.antisymm y z hyz (hxz ▸ hxy))⟩
  have lt_of_lt_le : ∀ x y z, lt x y → le y z → lt x z := fun x y z ⟨hxy, hne⟩ hyz =>
    ⟨hpo.trans x y z hxy hyz, fun hxz => hne (hpo.antisymm x y hxy (hxz ▸ hyz))⟩
  apply Classical.byContradiction
  intro hno_max
  have hex_strict_ub : ∀ C : Set P, IsChain le C → ∃ u : P, ∀ x, C x → lt x u := by
    intro C hC
    obtain ⟨u, hu⟩ := hchain C hC
    have hnot : ∃ v, le u v ∧ v ≠ u :=
      Classical.byContradiction fun hall =>
        hno_max ⟨u, fun x hux =>
          Classical.byContradiction fun hne => hall ⟨x, hux, hne⟩⟩
    obtain ⟨v, huv, hvu⟩ := hnot
    exact ⟨v, fun x hx => lt_of_le_lt x u v (hu x hx) ⟨huv, Ne.symm hvu⟩⟩
  have hex_base : ∃ x0 : P, True := by
    have ⟨u, _⟩ := hchain (fun _ => False) (fun _ _ h => False.elim h)
    exact ⟨u, trivial⟩
  let x0 : P := Classical.choose hex_base
  let succ : Set P → P := fun C =>
    @dite P (IsChain le C) (Classical.propDecidable _)
      (fun hC => Classical.choose (hex_strict_ub C hC))
      (fun _ => x0)
  have succ_spec : ∀ C : Set P, IsChain le C → ∀ x, C x → lt x (succ C) := by
    intro C hC x hx
    dsimp only [succ]
    rw [dite_eq_left hC]
    exact Classical.choose_spec (hex_strict_ub C hC) x hx
  let InitSeg : Set P → Set P → Prop :=
    fun A B => Set.subset A B ∧ ∀ a b, A a → B b → lt b a → A b
  let IsWO : Set P → Prop :=
    fun A => IsChain le A ∧ ∀ S : Set P, Set.subset S A → (∃ s, S s) → ∃ m, S m ∧ ∀ x, S x → le m x
  let pred : Set P → P → Set P := fun A x => fun y => A y ∧ lt y x
  let Good : Set P → Prop := fun A => IsWO A ∧ ∀ x, A x → x = succ (pred A x)
  have good_comp : ∀ A B, Good A → Good B → InitSeg A B ∨ InitSeg B A := by
    intro A B ⟨⟨hchA, hwoA⟩, hsuccA⟩ ⟨⟨hchB, hwoB⟩, hsuccB⟩
    let D : Set P := fun x => A x ∧ B x ∧ ∀ z, (A z ∧ lt z x) ↔ (B z ∧ lt z x)
    have hDA : InitSeg D A := by
      refine ⟨fun x hx => hx.1, ?_⟩
      intro a b ⟨_, _, hiff⟩ hb hba
      have hbB : B b := ((hiff b).mp ⟨hb, hba⟩).1
      refine ⟨hb, hbB, ?_⟩
      intro z
      constructor
      · rintro ⟨hzA, hzb⟩
        exact (hiff z).mp ⟨hzA, lt_trans z b a hzb hba⟩ |>.imp id (fun _ => hzb)
      · rintro ⟨hzB, hzb⟩
        exact (hiff z).mpr ⟨hzB, lt_trans z b a hzb hba⟩ |>.imp id (fun _ => hzb)
    have hDB : InitSeg D B := by
      refine ⟨fun x hx => hx.2.1, ?_⟩
      intro a b ⟨_, _, hiff⟩ hb hba
      have hbA : A b := ((hiff b).mpr ⟨hb, hba⟩).1
      refine ⟨hbA, hb, ?_⟩
      intro z
      constructor
      · rintro ⟨hzA, hzb⟩
        exact (hiff z).mp ⟨hzA, lt_trans z b a hzb hba⟩ |>.imp id (fun _ => hzb)
      · rintro ⟨hzB, hzb⟩
        exact (hiff z).mpr ⟨hzB, lt_trans z b a hzb hba⟩ |>.imp id (fun _ => hzb)
    cases Classical.em (∃ x, A x ∧ ¬ D x) with
    | inr hnoA =>
      left
      have hsub : Set.subset A D := fun x hx =>
        Classical.byContradiction fun hnd => hnoA ⟨x, hx, hnd⟩
      refine ⟨fun x hx => (hsub x hx).2.1, ?_⟩
      intro a b ha hb hba
      exact hDA.1 b (hDB.2 a b (hsub a ha) hb hba)
    | inl hneA =>
      cases Classical.em (∃ x, B x ∧ ¬ D x) with
      | inr hnoB =>
        right
        have hsub : Set.subset B D := fun x hx =>
          Classical.byContradiction fun hnd => hnoB ⟨x, hx, hnd⟩
        refine ⟨fun x hx => (hsub x hx).1, ?_⟩
        intro a b ha hb hba
        exact hDB.1 b (hDA.2 a b (hsub a ha) hb hba)
      | inl hneB =>
        obtain ⟨a, ⟨haA, haND⟩, haMin⟩ := hwoA (fun x => A x ∧ ¬ D x) (fun _ h => h.1) hneA
        obtain ⟨b, ⟨hbB, hbND⟩, hbMin⟩ := hwoB (fun x => B x ∧ ¬ D x) (fun _ h => h.1) hneB
        have hpredA : pred A a = D := by
          apply Set.ext
          intro z
          constructor
          · rintro ⟨hzA, hza⟩
            exact Classical.byContradiction fun hnd => by
              have hle : le a z := haMin z ⟨hzA, hnd⟩
              exact hza.2 (hpo.antisymm z a hza.1 hle)
          · intro hzD
            refine ⟨hzD.1, ?_⟩
            cases hchA z a hzD.1 haA with
            | inl hza =>
              refine ⟨hza, ?_⟩
              intro heq
              exact haND (heq ▸ hzD)
            | inr haz =>
              exfalso
              cases Classical.em (a = z) with
              | inl heq => exact haND (heq ▸ hzD)
              | inr hne => exact haND (hDA.2 z a hzD haA ⟨haz, hne⟩)
        have hpredB : pred B b = D := by
          apply Set.ext
          intro z
          constructor
          · rintro ⟨hzB, hzb⟩
            exact Classical.byContradiction fun hnd => by
              have hle : le b z := hbMin z ⟨hzB, hnd⟩
              exact hzb.2 (hpo.antisymm z b hzb.1 hle)
          · intro hzD
            refine ⟨hzD.2.1, ?_⟩
            cases hchB z b hzD.2.1 hbB with
            | inl hzb =>
              refine ⟨hzb, ?_⟩
              intro heq
              exact hbND (heq ▸ hzD)
            | inr hbz =>
              exfalso
              cases Classical.em (b = z) with
              | inl heq => exact hbND (heq ▸ hzD)
              | inr hne => exact hbND (hDB.2 z b hzD hbB ⟨hbz, hne⟩)
        have hab : a = b := by
          calc
            a = succ (pred A a) := hsuccA a haA
            _ = succ D := congrArg succ hpredA
            _ = succ (pred B b) := congrArg succ hpredB.symm
            _ = b := (hsuccB b hbB).symm
        exfalso
        apply haND
        refine ⟨haA, hab ▸ hbB, ?_⟩
        intro z
        change pred A a z ↔ pred B a z
        rw [hpredA, hab, hpredB]
  let M : Set P := fun x => ∃ A, Good A ∧ A x
  have hAM : ∀ A, Good A → InitSeg A M := by
    intro A hA
    refine ⟨fun x hx => ⟨A, hA, hx⟩, ?_⟩
    intro a b ha ⟨B, hB, hb⟩ hba
    cases good_comp A B hA hB with
    | inl hAB => exact hAB.2 a b ha hb hba
    | inr hBA => exact hBA.1 b hb
  have hM_chain : IsChain le M := by
    intro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
    cases good_comp A B hA hB with
    | inl hAB => exact hB.1.1 x y (hAB.1 x hx) hy
    | inr hBA => exact hA.1.1 x y hx (hBA.1 y hy)
  have hM_wo : IsWO M := by
    refine ⟨hM_chain, ?_⟩
    intro S hSM ⟨s, hs⟩
    obtain ⟨A, hA, hsA⟩ := hSM s hs
    obtain ⟨m, ⟨hmS, hmA⟩, hmMin⟩ := hA.1.2 (fun x => S x ∧ A x) (fun _ h => h.2) ⟨s, hs, hsA⟩
    refine ⟨m, hmS, ?_⟩
    intro x hxS
    cases hM_chain m x (hSM m hmS) (hSM x hxS) with
    | inl hmx => exact hmx
    | inr hxm =>
      cases Classical.em (x = m) with
      | inl heq => exact heq ▸ hpo.refl m
      | inr hne =>
        have hxA : A x := (hAM A hA).2 m x hmA (hSM x hxS) ⟨hxm, hne⟩
        exact hmMin x ⟨hxS, hxA⟩
  have hM_good : Good M := by
    refine ⟨hM_wo, ?_⟩
    intro x ⟨A, hA, hxA⟩
    have hpred : pred M x = pred A x := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨hyM, hyx⟩
        exact ⟨(hAM A hA).2 x y hxA hyM hyx, hyx⟩
      · rintro ⟨hyA, hyx⟩
        exact ⟨(hAM A hA).1 y hyA, hyx⟩
    rw [hpred]
    exact hA.2 x hxA
  let u : P := succ M
  have hlt_u : ∀ x, M x → lt x u := succ_spec M hM_chain
  have hu_not_M : ¬ M u := fun hu => lt_irrefl u (hlt_u u hu)
  let M' : Set P := fun x => M x ∨ x = u
  have hM'_chain : IsChain le M' := by
    intro x y hx hy
    rcases hx with hxM | rfl <;> rcases hy with hyM | rfl
    · exact hM_chain x y hxM hyM
    · exact Or.inl (hlt_u x hxM).1
    · exact Or.inr (hlt_u y hyM).1
    · exact Or.inl (hpo.refl u)
  have hM'_wo : IsWO M' := by
    refine ⟨hM'_chain, ?_⟩
    intro S hSM' ⟨s, hs⟩
    cases Classical.em (∃ y, S y ∧ M y) with
    | inl hne =>
      obtain ⟨m, ⟨hmS, hmM⟩, hmMin⟩ := hM_wo.2 (fun y => S y ∧ M y) (fun _ h => h.2) hne
      refine ⟨m, hmS, ?_⟩
      intro x hxS
      rcases hSM' x hxS with hxM | rfl
      · exact hmMin x ⟨hxS, hxM⟩
      · exact (hlt_u m hmM).1
    | inr hno =>
      have hs_eq : s = u := by
        rcases hSM' s hs with hsM | rfl
        · exact False.elim (hno ⟨s, hs, hsM⟩)
        · rfl
      refine ⟨u, hs_eq ▸ hs, ?_⟩
      intro x hxS
      rcases hSM' x hxS with hxM | rfl
      · exact False.elim (hno ⟨x, hxS, hxM⟩)
      · exact hpo.refl u
  have hM'_good : Good M' := by
    refine ⟨hM'_wo, ?_⟩
    intro x hx
    rcases hx with hxM | rfl
    · have hpred : pred M' x = pred M x := by
        apply Set.ext
        intro y
        constructor
        · rintro ⟨hyM | rfl, hyx⟩
          · exact ⟨hyM, hyx⟩
          · exact False.elim (lt_irrefl x (lt_trans x u x (hlt_u x hxM) hyx))
        · rintro ⟨hyM, hyx⟩
          exact ⟨Or.inl hyM, hyx⟩
      rw [hpred]
      exact hM_good.2 x hxM
    · have hpred : pred M' u = M := by
        apply Set.ext
        intro y
        constructor
        · rintro ⟨hyM | rfl, hyu⟩
          · exact hyM
          · exact False.elim (lt_irrefl u hyu)
        · intro hyM
          exact ⟨Or.inl hyM, hlt_u y hyM⟩
      rw [hpred]
  exact hu_not_M ⟨M', hM'_good, Or.inr rfl⟩
-- @end:v1-c01-s03-thm-zorn

-- =========================================================================
-- 系：ハウスドルフの極大原理（極大鎖の存在）
-- =========================================================================

-- @begin:v1-c01-s03-cor-max-chain
theorem cor_hausdorff_maximal_chain {P : Type u} (le : P → P → Prop) (hpo : PartialOrderRel le) :
    ∃ C : Set P, IsChain le C ∧ ∀ C' : Set P, IsChain le C' → Set.subset C C' → C' = C := by
  let _ := hpo
  let Ch := { C : Set P // IsChain le C }
  let subRel : Ch → Ch → Prop := fun C₁ C₂ => Set.subset C₁.val C₂.val
  have hsubPO : PartialOrderRel subRel :=
    { refl := fun _ _ h => h
      antisymm := fun C₁ C₂ h₁₂ h₂₁ => Subtype.ext (Set.ext fun x => ⟨h₁₂ x, h₂₁ x⟩)
      trans := fun _ _ _ h₁₂ h₂₃ x hx => h₂₃ x (h₁₂ x hx) }
  have hsubChain : ∀ K : Set Ch, IsChain subRel K → ∃ U : Ch, IsUpperBound subRel K U := by
    intro K hK
    let Uset : Set P := fun x => ∃ C : Ch, K C ∧ C.val x
    have hUchain : IsChain le Uset := by
      intro x y ⟨C₁, hK₁, hx⟩ ⟨C₂, hK₂, hy⟩
      cases hK C₁ C₂ hK₁ hK₂ with
      | inl h₁₂ => exact C₂.property x y (h₁₂ x hx) hy
      | inr h₂₁ => exact C₁.property x y hx (h₂₁ y hy)
    exact ⟨⟨Uset, hUchain⟩, fun C hKC x hx => ⟨C, hKC, hx⟩⟩
  obtain ⟨M, hMmax⟩ := thm_zorn_lemma subRel hsubPO hsubChain
  refine ⟨M.val, M.property, ?_⟩
  intro C' hC' hsub
  have heq : (⟨C', hC'⟩ : Ch) = M := hMmax ⟨C', hC'⟩ hsub
  exact congrArg Subtype.val heq
-- @end:v1-c01-s03-cor-max-chain

end MathTextbook.Vol1.Ch01
