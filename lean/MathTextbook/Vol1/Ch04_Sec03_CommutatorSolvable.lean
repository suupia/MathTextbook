import MathTextbook.Vol1.Ch02_Sec10_IsoTheorems

/-
  MathTextbook — 第1巻 第4章 4.3「交換子群と可解群」
  交換子群の正規性・アーベル化の普遍性・可解群の部分群/剰余群/拡大に関する閉性の形式証明。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u

/-- 2 元 `a, b` の交換子 `[a, b] = a b a⁻¹ b⁻¹`。 -/
def comm {G : Type u} [Group G] (a b : G) : G :=
  a * b * a⁻¹ * b⁻¹

/-- 交換子全体の集合。 -/
def commSet (G : Type u) [Group G] : Set G :=
  fun x => ∃ a b : G, x = comm a b

/-- 交換子群 `[G, G]`（交換子全体で生成される部分群）。 -/
def commSubgroup (G : Type u) [Group G] : Subgroup G :=
  Subgroup.closure (commSet G)

/-- 導来列（交換子列）`G⁽⁰⁾ = G`, `G⁽ᵏ⁺¹⁾ = [G⁽ᵏ⁾, G⁽ᵏ⁾]`。 -/
def derivedSeries (G : Type u) [Group G] : Nat → Subgroup G
  | 0 => { carrier := fun _ => True, one_mem := trivial, mul_mem := fun _ _ => trivial, inv_mem := fun _ => trivial }
  | k + 1 =>
    let Dk := derivedSeries G k
    Subgroup.closure (fun x => ∃ a b : G, Dk.carrier a ∧ Dk.carrier b ∧ x = comm a b)

/-- 群 `G` が可解群であること（ある `k` で `G⁽ᵏ⁾ = {e}`）。 -/
def IsSolvable (G : Type u) [Group G] : Prop :=
  ∃ k : Nat, ∀ x : G, (derivedSeries G k).carrier x → x = e

-- =========================================================================
-- 4.3.1 交換子群の正規性とアーベル化の普遍性
-- =========================================================================

-- @begin:v1-c04-s03-thm-comm-normal-abelian
theorem thm_comm_isNormal (G : Type u) [Group G] : IsNormal (commSubgroup G) := by
  intro g x hx
  -- g⁻¹ [G,G] g を含む部分群 K を考える
  let K : Subgroup G :=
    { carrier := fun y => (commSubgroup G).carrier (g * y * g⁻¹)
      one_mem := by
        show (commSubgroup G).carrier (g * e * g⁻¹)
        rw [gmul_one, gmul_inv]
        exact (commSubgroup G).one_mem
      mul_mem := fun {a b} ha hb => by
        show (commSubgroup G).carrier (g * (a * b) * g⁻¹)
        have heq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by
          calc
            g * (a * b) * g⁻¹ = g * (a * (e * b)) * g⁻¹ := by rw [one_gmul]
            _ = g * (a * ((g⁻¹ * g) * b)) * g⁻¹ := by rw [inv_gmul]
            _ = (g * a * g⁻¹) * (g * b * g⁻¹) := by simp only [gmul_assoc]
        rw [heq]
        exact (commSubgroup G).mul_mem ha hb
      inv_mem := fun {a} ha => by
        show (commSubgroup G).carrier (g * a⁻¹ * g⁻¹)
        have heq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by
          rw [prop_inv_mul_rev, prop_inv_mul_rev, prop_inv_inv]
          simp only [gmul_assoc]
        rw [heq]
        exact (commSubgroup G).inv_mem ha }
  have hsub : Set.subset (commSet G) K.carrier := by
    rintro _ ⟨a, b, rfl⟩
    show (commSubgroup G).carrier (g * comm a b * g⁻¹)
    have hconj : g * comm a b * g⁻¹ = comm (g * a * g⁻¹) (g * b * g⁻¹) := by
      simp only [comm, prop_inv_mul_rev, prop_inv_inv, gmul_assoc]
      rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul]
      rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul]
      rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul]
    rw [hconj]
    exact thm_subset_closure (commSet G) _ ⟨g * a * g⁻¹, g * b * g⁻¹, rfl⟩
  exact (thm_closure_le_iff (commSet G) K).mpr hsub x hx

theorem thm_quotient_abelian_iff_comm_subset {G : Type u} [Group G]
    (N : Subgroup G) (hN : IsNormal N) :
    (∀ a b : Quotient (leftCosetSetoid N),
      @Group.mul _ (quotientGroup N hN) a b = @Group.mul _ (quotientGroup N hN) b a) ↔
    Set.subset (commSubgroup G).carrier N.carrier := by
  let qN : Group (Quotient (leftCosetSetoid N)) := quotientGroup N hN
  constructor
  · intro hcomm
    apply (thm_closure_le_iff (commSet G) N).mpr
    rintro _ ⟨a, b, rfl⟩
    have hq : Quotient.mk (leftCosetSetoid N) (a * b) =
        Quotient.mk (leftCosetSetoid N) (b * a) :=
      hcomm (Quotient.mk (leftCosetSetoid N) a) (Quotient.mk (leftCosetSetoid N) b)
    have hrel : N.carrier ((b * a)⁻¹ * (a * b)) := Quotient.exact hq.symm
    have hconj := hN (a * b) ((b * a)⁻¹ * (a * b)) hrel
    have heq : (a * b) * ((b * a)⁻¹ * (a * b)) * (a * b)⁻¹ = comm a b := by
      simp only [comm, prop_inv_mul_rev, gmul_assoc]
      rw [← gmul_assoc b b⁻¹ a⁻¹, gmul_inv, one_gmul, gmul_inv, gmul_one]
    rw [heq] at hconj
    exact hconj
  · intro hsub a b
    refine Quotient.inductionOn₂ a b fun x y => ?_
    show Quotient.mk (leftCosetSetoid N) (x * y) = Quotient.mk (leftCosetSetoid N) (y * x)
    apply Quotient.sound
    show N.carrier ((x * y)⁻¹ * (y * x))
    have hc' : N.carrier (comm y⁻¹ x⁻¹) :=
      hsub _ (thm_subset_closure (commSet G) _ ⟨y⁻¹, x⁻¹, rfl⟩)
    have heq2 : (x * y)⁻¹ * (y * x) = comm y⁻¹ x⁻¹ := by
      simp only [comm, prop_inv_mul_rev, prop_inv_inv, gmul_assoc]
    rw [heq2]
    exact hc'
-- @end:v1-c04-s03-thm-comm-normal-abelian

-- =========================================================================
-- 4.3.2 可解群の部分群・剰余群・拡大
-- =========================================================================

/-- 群準同型 `φ : G → H` は導来列を保存する：`φ(G⁽ᵏ⁾) ⊆ H⁽ᵏ⁾`。 -/
theorem hom_maps_derivedSeries {G : Type u} {H : Type u} [Group G] [Group H]
    (φ : GroupHom G H) (k : Nat) :
    ∀ x : G, (derivedSeries G k).carrier x → (derivedSeries H k).carrier (φ.toFun x) := by
  induction k with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro x hx
    let K : Subgroup G :=
      { carrier := fun g => (derivedSeries H (n + 1)).carrier (φ.toFun g)
        one_mem := by
          show (derivedSeries H (n + 1)).carrier (φ.toFun e)
          rw [prop_hom_map_one]
          exact (derivedSeries H (n + 1)).one_mem
        mul_mem := fun ha hb => by
          show (derivedSeries H (n + 1)).carrier (φ.toFun (_ * _))
          rw [φ.map_mul]
          exact (derivedSeries H (n + 1)).mul_mem ha hb
        inv_mem := fun ha => by
          show (derivedSeries H (n + 1)).carrier (φ.toFun _⁻¹)
          rw [prop_hom_map_inv]
          exact (derivedSeries H (n + 1)).inv_mem ha }
    apply (thm_closure_le_iff _ K).mpr _ x hx
    rintro _ ⟨a, b, ha, hb, rfl⟩
    show (derivedSeries H (n + 1)).carrier (φ.toFun (comm a b))
    have hc : φ.toFun (comm a b) = comm (φ.toFun a) (φ.toFun b) := by
      simp only [comm, φ.map_mul, prop_hom_map_inv]
    rw [hc]
    exact thm_subset_closure _ _ ⟨φ.toFun a, φ.toFun b, ih a ha, ih b hb, rfl⟩

-- @begin:v1-c04-s03-thm-solvable-subgroup-quotient
theorem thm_solvable_subgroup {G : Type u} [Group G] (hsol : IsSolvable G) (H : Subgroup G) :
    IsSolvable H.Elem := by
  obtain ⟨k, hk⟩ := hsol
  refine ⟨k, ?_⟩
  let incl : GroupHom H.Elem G := ⟨Subtype.val, fun _ _ => rfl⟩
  intro x hx
  apply Subtype.ext
  exact hk x.val (hom_maps_derivedSeries incl k x hx)

theorem thm_solvable_quotient {G : Type u} [Group G] (hsol : IsSolvable G)
    (N : Subgroup G) (hN : IsNormal N) :
    @IsSolvable (Quotient (leftCosetSetoid N)) (quotientGroup N hN) := by
  let qN : Group (Quotient (leftCosetSetoid N)) := quotientGroup N hN
  let π : @GroupHom G (Quotient (leftCosetSetoid N)) _ qN := quotientMkHom N hN
  obtain ⟨k, hk⟩ := hsol
  refine ⟨k, ?_⟩
  have hsub : ∀ m : Nat, ∀ q : Quotient (leftCosetSetoid N),
      (@derivedSeries _ qN m).carrier q → ∃ x : G, (derivedSeries G m).carrier x ∧ π.toFun x = q := by
    intro m
    induction m with
    | zero =>
      intro q _
      refine Quotient.inductionOn q fun g => ⟨g, trivial, rfl⟩
    | succ n ih =>
      let imgSub : @Subgroup (Quotient (leftCosetSetoid N)) qN :=
        { carrier := fun y => ∃ x : G, (derivedSeries G (n + 1)).carrier x ∧ π.toFun x = y
          one_mem := ⟨e, (derivedSeries G (n + 1)).one_mem, @prop_hom_map_one _ _ _ qN π⟩
          mul_mem := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a * b, (derivedSeries G (n + 1)).mul_mem ha hb, π.map_mul a b⟩
          inv_mem := by
            rintro _ ⟨a, ha, rfl⟩
            exact ⟨a⁻¹, (derivedSeries G (n + 1)).inv_mem ha, @prop_hom_map_inv _ _ _ qN π a⟩ }
      intro q hq
      apply (@thm_closure_le_iff _ qN _ imgSub).mpr _ q hq
      rintro _ ⟨a, b, ha, hb, rfl⟩
      obtain ⟨x, hx, rfl⟩ := ih a ha
      obtain ⟨y, hy, rfl⟩ := ih b hb
      refine ⟨comm x y, thm_subset_closure _ _ ⟨x, y, hx, hy, rfl⟩, ?_⟩
      simp only [comm, π.map_mul, @prop_hom_map_inv _ _ _ qN π]
  intro q hq
  obtain ⟨x, hx, rfl⟩ := hsub k q hq
  rw [hk x hx]
  exact @prop_hom_map_one _ _ _ qN π
-- @end:v1-c04-s03-thm-solvable-subgroup-quotient

-- @begin:v1-c04-s03-thm-solvable-extension
theorem thm_solvable_extension {G : Type u} [Group G] (N : Subgroup G) (hN : IsNormal N)
    (hsolN : IsSolvable N.Elem)
    (hsolQ : @IsSolvable (Quotient (leftCosetSetoid N)) (quotientGroup N hN)) :
    IsSolvable G := by
  let qN : Group (Quotient (leftCosetSetoid N)) := quotientGroup N hN
  let π : @GroupHom G (Quotient (leftCosetSetoid N)) _ qN := quotientMkHom N hN
  obtain ⟨j, hj⟩ := hsolQ
  obtain ⟨i, hi⟩ := hsolN
  have hGj_in_N : ∀ x : G, (derivedSeries G j).carrier x → N.carrier x := by
    intro x hx
    have hq := hj (π.toFun x) (@hom_maps_derivedSeries G _ _ qN π j x hx)
    have hker : (@GroupHom.ker G _ _ qN π).carrier x := hq
    rwa [thm_quotient_mk_ker N hN] at hker
  have hshift : ∀ m : Nat, ∀ x : G, (derivedSeries G (j + m)).carrier x →
      ∃ n : N.Elem, (derivedSeries N.Elem m).carrier n ∧ n.val = x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      exact ⟨⟨x, hGj_in_N x hx⟩, trivial, rfl⟩
    | succ m' ih =>
      let K : Subgroup G :=
        { carrier := fun y => ∃ n : N.Elem, (derivedSeries N.Elem (m' + 1)).carrier n ∧ n.val = y
          one_mem := ⟨e, (derivedSeries N.Elem (m' + 1)).one_mem, rfl⟩
          mul_mem := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a * b, (derivedSeries N.Elem (m' + 1)).mul_mem ha hb, rfl⟩
          inv_mem := by
            rintro _ ⟨a, ha, rfl⟩
            exact ⟨a⁻¹, (derivedSeries N.Elem (m' + 1)).inv_mem ha, rfl⟩ }
      intro x hx
      have hx' : (derivedSeries G (j + m' + 1)).carrier x := hx
      apply (thm_closure_le_iff _ K).mpr _ x hx'
      rintro _ ⟨a, b, ha, hb, rfl⟩
      obtain ⟨na, hna, rfl⟩ := ih a ha
      obtain ⟨nb, hnb, rfl⟩ := ih b hb
      exact ⟨comm na nb, thm_subset_closure _ _ ⟨na, nb, hna, hnb, rfl⟩, rfl⟩
  refine ⟨j + i, ?_⟩
  intro x hx
  obtain ⟨n, hn, rfl⟩ := hshift i x hx
  exact congrArg Subtype.val (hi n hn)
-- @end:v1-c04-s03-thm-solvable-extension

end MathTextbook.Vol1.Ch04
