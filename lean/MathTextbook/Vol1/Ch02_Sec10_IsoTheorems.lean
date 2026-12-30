import MathTextbook.Vol1.Ch02_Sec08_NormalQuotient

/-
  MathTextbook — 第1巻 第2章 2.10「準同型定理」
  第 1・第 2・第 3 準同型定理の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u v

/-- 補助：`a⁻¹ * b = e` ならば `a = b`。 -/
private theorem eq_of_inv_mul_eq_one {G : Type u} [Group G] {a b : G}
    (h : a⁻¹ * b = e) : a = b := by
  calc
    a = a * e := (gmul_one a).symm
    _ = a * (a⁻¹ * b) := by rw [h]
    _ = (a * a⁻¹) * b := (gmul_assoc a a⁻¹ b).symm
    _ = e * b := by rw [gmul_inv]
    _ = b := one_gmul b

-- =========================================================================
-- 2.10.1 剰余群の普遍性と第 1 準同型定理
-- =========================================================================

-- @begin:v1-c02-s10-thm-first-iso
theorem thm_quotient_group_universal {G : Type u} {H : Type v} [Group G] [Group H]
    (N : Subgroup G) (hN : IsNormal N) (φ : GroupHom G H)
    (hsub : Set.subset N.carrier φ.ker.carrier) :
    ∃ ψ : @GroupHom (Quotient (leftCosetSetoid N)) H (quotientGroup N hN) _,
      @GroupHom.comp G (Quotient (leftCosetSetoid N)) H _ (quotientGroup N hN) _
          ψ (quotientMkHom N hN) = φ ∧
        ∀ ψ' : @GroupHom (Quotient (leftCosetSetoid N)) H (quotientGroup N hN) _,
          @GroupHom.comp G (Quotient (leftCosetSetoid N)) H _ (quotientGroup N hN) _
            ψ' (quotientMkHom N hN) = φ → ψ' = ψ := by
  let qN : Group (Quotient (leftCosetSetoid N)) := quotientGroup N hN
  let ψ : @GroupHom (Quotient (leftCosetSetoid N)) H qN _ :=
    @GroupHom.mk (Quotient (leftCosetSetoid N)) H qN _
      (Quotient.lift φ.toFun fun a b hab => by
        have hker : φ.toFun (a⁻¹ * b) = e := hsub _ hab
        rw [φ.map_mul, prop_hom_map_inv] at hker
        exact eq_of_inv_mul_eq_one hker)
      (fun q₁ q₂ => by
        refine Quotient.inductionOn₂ q₁ q₂ fun a b => ?_
        exact φ.map_mul a b)
  refine ⟨ψ, rfl, ?_⟩
  intro ψ' h'
  apply @GroupHom.ext _ _ qN _
  intro q
  refine Quotient.inductionOn q fun x => ?_
  exact congrFun (congrArg GroupHom.toFun h') x

theorem thm_first_iso {G : Type u} {H : Type v} [Group G] [Group H] (φ : GroupHom G H) :
    ∃ ψ : @GroupHom (Quotient (leftCosetSetoid φ.ker)) φ.im.Elem
        (quotientGroup φ.ker (thm_ker_isNormal φ)) _,
      @IsGroupIso (Quotient (leftCosetSetoid φ.ker)) φ.im.Elem
        (quotientGroup φ.ker (thm_ker_isNormal φ)) _ ψ ∧
      ∀ x : G, ((@GroupHom.toFun _ _ (quotientGroup φ.ker (thm_ker_isNormal φ)) _ ψ)
        (Quotient.mk (leftCosetSetoid φ.ker) x)).val = φ.toFun x := by
  let qK : Group (Quotient (leftCosetSetoid φ.ker)) := quotientGroup φ.ker (thm_ker_isNormal φ)
  let ψ : @GroupHom (Quotient (leftCosetSetoid φ.ker)) φ.im.Elem qK _ :=
    @GroupHom.mk (Quotient (leftCosetSetoid φ.ker)) φ.im.Elem qK _
      (Quotient.lift (fun x => ⟨φ.toFun x, ⟨x, rfl⟩⟩) fun a b hab => by
        apply Subtype.ext
        have hker : φ.toFun (a⁻¹ * b) = e := hab
        rw [φ.map_mul, prop_hom_map_inv] at hker
        exact eq_of_inv_mul_eq_one hker)
      (fun q₁ q₂ => by
        refine Quotient.inductionOn₂ q₁ q₂ fun a b => ?_
        exact Subtype.ext (φ.map_mul a b))
  refine ⟨ψ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ heq
    intro a b hab
    apply Quotient.sound
    show φ.toFun (a⁻¹ * b) = e
    have hf : φ.toFun a = φ.toFun b := congrArg Subtype.val hab
    rw [φ.map_mul, prop_hom_map_inv, hf, inv_gmul]
  · rintro ⟨y, x, rfl⟩
    exact ⟨Quotient.mk (leftCosetSetoid φ.ker) x, rfl⟩
-- @end:v1-c02-s10-thm-first-iso

-- =========================================================================
-- 2.10.2 第 2 準同型定理
-- =========================================================================

/-- 部分群 `H` と正規部分群 `N` の積 `HN`（部分群）。 -/
def subgroupProd {G : Type u} [Group G] (H N : Subgroup G) (hN : IsNormal N) : Subgroup G where
  carrier x := ∃ h : G, H.carrier h ∧ ∃ n : G, N.carrier n ∧ x = h * n
  one_mem := ⟨e, H.one_mem, e, N.one_mem, (gmul_one e).symm⟩
  mul_mem := by
    rintro _ _ ⟨h₁, hh₁, n₁, hn₁, rfl⟩ ⟨h₂, hh₂, n₂, hn₂, rfl⟩
    refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * n₁ * (h₂⁻¹)⁻¹) * n₂,
      N.mul_mem (hN h₂⁻¹ n₁ hn₁) hn₂, ?_⟩
    rw [prop_inv_inv]
    simp only [gmul_assoc]
    rw [← gmul_assoc h₂ h₂⁻¹ _, gmul_inv, one_gmul]
  inv_mem := by
    rintro _ ⟨h, hh, n, hn, rfl⟩
    refine ⟨h⁻¹, H.inv_mem hh, h * n⁻¹ * h⁻¹, hN h n⁻¹ (N.inv_mem hn), ?_⟩
    rw [prop_inv_mul_rev]
    simp only [gmul_assoc]
    rw [← gmul_assoc h⁻¹ h _, inv_gmul, one_gmul]

-- @begin:v1-c02-s10-thm-second-iso
theorem thm_second_iso {G : Type u} [Group G] (H N : Subgroup G) (hN : IsNormal N) :
    let HN := subgroupProd H N hN
    let NinHN : Subgroup HN.Elem :=
      { carrier := fun x => N.carrier x.val
        one_mem := N.one_mem
        mul_mem := fun ha hb => N.mul_mem ha hb
        inv_mem := fun ha => N.inv_mem ha }
    let HcapN : Subgroup H.Elem :=
      { carrier := fun h => N.carrier h.val
        one_mem := N.one_mem
        mul_mem := fun ha hb => N.mul_mem ha hb
        inv_mem := fun ha => N.inv_mem ha }
    ∃ (hNorm1 : IsNormal NinHN) (hNorm2 : IsNormal HcapN)
      (ψ : @GroupHom (Quotient (leftCosetSetoid HcapN)) (Quotient (leftCosetSetoid NinHN))
        (quotientGroup HcapN hNorm2) (quotientGroup NinHN hNorm1)),
      @IsGroupIso (Quotient (leftCosetSetoid HcapN)) (Quotient (leftCosetSetoid NinHN))
        (quotientGroup HcapN hNorm2) (quotientGroup NinHN hNorm1) ψ := by
  intro HN NinHN HcapN
  have hNorm1 : IsNormal NinHN := fun g x hx => hN g.val x.val hx
  have hNorm2 : IsNormal HcapN := fun g x hx => hN g.val x.val hx
  let q1 : Group (Quotient (leftCosetSetoid NinHN)) := quotientGroup NinHN hNorm1
  let q2 : Group (Quotient (leftCosetSetoid HcapN)) := quotientGroup HcapN hNorm2
  let incl : GroupHom H.Elem HN.Elem :=
    { toFun := fun h => ⟨h.val, ⟨h.val, h.property, e, N.one_mem, (gmul_one _).symm⟩⟩
      map_mul := fun _ _ => rfl }
  let φ : @GroupHom H.Elem (Quotient (leftCosetSetoid NinHN)) _ q1 :=
    @GroupHom.comp H.Elem HN.Elem (Quotient (leftCosetSetoid NinHN)) _ _ q1
      (quotientMkHom NinHN hNorm1) incl
  have hker_eq : @GroupHom.ker H.Elem (Quotient (leftCosetSetoid NinHN)) _ q1 φ = HcapN := by
    apply Subgroup.ext
    intro h
    show Quotient.mk (leftCosetSetoid NinHN) (incl.toFun h) =
        Quotient.mk (leftCosetSetoid NinHN) e ↔ N.carrier h.val
    constructor
    · intro hq
      have hrel : N.carrier (h.val⁻¹ * e) := Quotient.exact hq
      rw [gmul_one] at hrel
      have := N.inv_mem hrel
      rwa [prop_inv_inv] at this
    · intro hh
      apply Quotient.sound
      show N.carrier (h.val⁻¹ * e)
      rw [gmul_one]
      exact N.inv_mem hh
  have hsurj : ∀ q : Quotient (leftCosetSetoid NinHN), ∃ h : H.Elem, φ.toFun h = q := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    obtain ⟨h, hh, n, hn, hx⟩ := x.property
    refine ⟨⟨h, hh⟩, ?_⟩
    apply Quotient.sound
    show N.carrier (h⁻¹ * x.val)
    rw [hx, ← gmul_assoc, inv_gmul, one_gmul]
    exact hn
  let ψ : @GroupHom (Quotient (leftCosetSetoid HcapN)) (Quotient (leftCosetSetoid NinHN)) q2 q1 :=
    @GroupHom.mk (Quotient (leftCosetSetoid HcapN)) (Quotient (leftCosetSetoid NinHN)) q2 q1
      (Quotient.lift φ.toFun fun a b hab => by
        have hker_mem : (@GroupHom.ker H.Elem (Quotient (leftCosetSetoid NinHN)) _ q1 φ).carrier (a⁻¹ * b) := by
          rw [hker_eq]
          exact hab
        have hker : φ.toFun (a⁻¹ * b) = @e _ q1 := hker_mem
        rw [φ.map_mul, @prop_hom_map_inv _ _ _ q1 φ] at hker
        exact @eq_of_inv_mul_eq_one _ q1 (φ.toFun a) (φ.toFun b) hker)
      (fun q₁ q₂ => by
        refine Quotient.inductionOn₂ q₁ q₂ fun a b => ?_
        exact φ.map_mul a b)
  refine ⟨hNorm1, hNorm2, ψ, ?_, ?_⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ heq
    intro a b hab
    apply Quotient.sound
    rw [← hker_eq]
    show φ.toFun (a⁻¹ * b) = @e _ q1
    have hab' : φ.toFun a = φ.toFun b := hab
    rw [φ.map_mul, @prop_hom_map_inv _ _ _ q1 φ, hab', @inv_gmul _ q1]
  · intro q
    obtain ⟨h, hh⟩ := hsurj q
    exact ⟨Quotient.mk (leftCosetSetoid HcapN) h, hh⟩
-- @end:v1-c02-s10-thm-second-iso

-- =========================================================================
-- 2.10.3 第 3 準同型定理
-- =========================================================================

-- @begin:v1-c02-s10-thm-third-iso
theorem thm_third_iso {G : Type u} [Group G] (N K : Subgroup G)
    (hN : IsNormal N) (hK : IsNormal K) (hsub : Set.subset N.carrier K.carrier) :
    let qN : Group (Quotient (leftCosetSetoid N)) := quotientGroup N hN
    let qK : Group (Quotient (leftCosetSetoid K)) := quotientGroup K hK
    ∃ (KN : @Subgroup (Quotient (leftCosetSetoid N)) qN)
      (hKN : @IsNormal (Quotient (leftCosetSetoid N)) qN KN)
      (ψ : @GroupHom
        (Quotient (@leftCosetSetoid (Quotient (leftCosetSetoid N)) qN KN))
        (Quotient (leftCosetSetoid K))
        (@quotientGroup (Quotient (leftCosetSetoid N)) qN KN hKN) qK),
      @IsGroupIso
        (Quotient (@leftCosetSetoid (Quotient (leftCosetSetoid N)) qN KN))
        (Quotient (leftCosetSetoid K))
        (@quotientGroup (Quotient (leftCosetSetoid N)) qN KN hKN) qK ψ := by
  intro qN qK
  let πK : @GroupHom G (Quotient (leftCosetSetoid K)) _ qK := quotientMkHom K hK
  have hsubKer : Set.subset N.carrier (@GroupHom.ker G (Quotient (leftCosetSetoid K)) _ qK πK).carrier := by
    rw [thm_quotient_mk_ker K hK]
    exact hsub
  obtain ⟨fbar, hfac, _⟩ := @thm_quotient_group_universal G (Quotient (leftCosetSetoid K)) _ qK N hN πK hsubKer
  let KN : @Subgroup (Quotient (leftCosetSetoid N)) qN :=
    @GroupHom.ker (Quotient (leftCosetSetoid N)) (Quotient (leftCosetSetoid K)) qN qK fbar
  have hKN : @IsNormal (Quotient (leftCosetSetoid N)) qN KN :=
    @thm_ker_isNormal (Quotient (leftCosetSetoid N)) (Quotient (leftCosetSetoid K)) qN qK fbar
  obtain ⟨ψ, hψ_iso, _⟩ :=
    @thm_first_iso (Quotient (leftCosetSetoid N)) (Quotient (leftCosetSetoid K)) qN qK fbar
  have hsurj : ∀ y : Quotient (leftCosetSetoid K), ∃ x : Quotient (leftCosetSetoid N), fbar.toFun x = y := by
    intro y
    refine Quotient.inductionOn y fun g => ?_
    refine ⟨Quotient.mk (leftCosetSetoid N) g, ?_⟩
    exact congrFun (congrArg GroupHom.toFun hfac) g
  let qKN : Group (@Quotient (Quotient (leftCosetSetoid N)) (@leftCosetSetoid _ qN KN)) :=
    @quotientGroup (Quotient (leftCosetSetoid N)) qN KN hKN
  let incl : @GroupHom (@Subgroup.Elem _ qK (@GroupHom.im _ _ qN qK fbar)) (Quotient (leftCosetSetoid K)) _ qK :=
    @GroupHom.mk _ _ _ qK Subtype.val (fun _ _ => rfl)
  have hincl_iso : @IsGroupIso _ _ _ qK incl :=
    ⟨fun _ _ h => Subtype.ext h, fun y => by
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨⟨y, ⟨x, hx⟩⟩, rfl⟩⟩
  refine ⟨KN, hKN, @GroupHom.comp _ _ _ qKN _ qK incl ψ,
    @prop_iso_comp _ _ _ qKN _ qK ψ incl hψ_iso hincl_iso⟩
-- @end:v1-c02-s10-thm-third-iso

end MathTextbook.Vol1.Ch02
