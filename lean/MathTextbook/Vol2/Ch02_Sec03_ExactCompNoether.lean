import MathTextbook.Vol2.Ch02_Sec02_FreeModuleDim

/-
  MathTextbook — 第2巻 第2章 2.3「完全系列・組成列とネーター加群」
  短完全系列の分裂補題・ネーター加群の短完全系列閉性の形式証明。
-/

namespace MathTextbook.Vol2.Ch02.ExactNoether

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch02.ModuleDef
open MathTextbook.Vol2.Ch02.FreeDet

universe u v

/-- 短完全系列 `0 → L → M → N → 0`。 -/
structure ShortExact (R : Type u) [Ring R] (L M N : Type v)
    [Module R L] [Module R M] [Module R N] where
  i : LinearMap R L M
  p : LinearMap R M N
  i_inj : ∀ a b, i.toFun a = i.toFun b → a = b
  p_surj : ∀ n, ∃ m, p.toFun m = n
  exact : ∀ m, p.toFun m = (Module.zero R) ↔ ∃ l, i.toFun l = m

-- =========================================================================
-- 2.3.1 短完全系列の分裂補題
-- =========================================================================

-- @begin:v2-c02-s03-thm-splitting-lemma
theorem thm_splitting_lemma {R : Type u} [Ring R] {L M N : Type v}
    [Module R L] [Module R M] [Module R N] (ses : ShortExact R L M N)
    (s : LinearMap R N M) (hs : ∀ n, ses.p.toFun (s.toFun n) = n) :
    ∃ φ : LinearMap R (L × N) M,
      (∀ x y, φ.toFun x = φ.toFun y → x = y) ∧
      (∀ m, ∃ x, φ.toFun x = m) := by
  let φ : LinearMap R (L × N) M := {
    toFun := fun x => (Module.add R) (ses.i.toFun x.1) (s.toFun x.2)
    map_add := fun a b => by
      show (Module.add R) (ses.i.toFun ((Module.add R) a.1 b.1)) (s.toFun ((Module.add R) a.2 b.2))
        = (Module.add R) ((Module.add R) (ses.i.toFun a.1) (s.toFun a.2))
                     ((Module.add R) (ses.i.toFun b.1) (s.toFun b.2))
      rw [ses.i.map_add, s.map_add]
      calc _ = (Module.add R) (ses.i.toFun a.1)
                ((Module.add R) ((Module.add R) (ses.i.toFun b.1) (s.toFun a.2)) (s.toFun b.2)) := by
              rw [Module.add_assoc, ← Module.add_assoc (ses.i.toFun b.1)]
        _ = (Module.add R) (ses.i.toFun a.1)
                ((Module.add R) ((Module.add R) (s.toFun a.2) (ses.i.toFun b.1)) (s.toFun b.2)) := by
              rw [Module.add_comm (ses.i.toFun b.1) (s.toFun a.2)]
        _ = _ := by rw [Module.add_assoc (s.toFun a.2), ← Module.add_assoc]
    map_smul := fun r a => by
      show (Module.add R) (ses.i.toFun (Module.smul r a.1)) (s.toFun (Module.smul r a.2))
        = Module.smul r ((Module.add R) (ses.i.toFun a.1) (s.toFun a.2))
      rw [ses.i.map_smul, s.map_smul, Module.smul_add]
  }
  have hpi : ∀ l, ses.p.toFun (ses.i.toFun l) = (Module.zero R) := fun l =>
    (ses.exact (ses.i.toFun l)).mpr ⟨l, rfl⟩
  refine ⟨φ, ?_, ?_⟩
  · intro ⟨l₁, n₁⟩ ⟨l₂, n₂⟩ heq
    have hn : n₁ = n₂ := by
      have hp := congrArg ses.p.toFun heq
      change ses.p.toFun ((Module.add R) (ses.i.toFun l₁) (s.toFun n₁))
          = ses.p.toFun ((Module.add R) (ses.i.toFun l₂) (s.toFun n₂)) at hp
      rw [ses.p.map_add, ses.p.map_add, hpi, hpi, hs, hs, Module.zero_add, Module.zero_add] at hp
      exact hp
    rw [hn] at heq
    have hi : ses.i.toFun l₁ = ses.i.toFun l₂ := by
      change (Module.add R) (ses.i.toFun l₁) (s.toFun n₂)
          = (Module.add R) (ses.i.toFun l₂) (s.toFun n₂) at heq
      calc ses.i.toFun l₁ = (Module.add R) (ses.i.toFun l₁) (Module.zero R) := (Module.add_zero _).symm
        _ = (Module.add R) (ses.i.toFun l₁) ((Module.add R) (s.toFun n₂) ((Module.neg R) (s.toFun n₂))) := by rw [Module.add_neg]
        _ = (Module.add R) ((Module.add R) (ses.i.toFun l₁) (s.toFun n₂)) ((Module.neg R) (s.toFun n₂)) := (Module.add_assoc _ _ _).symm
        _ = (Module.add R) ((Module.add R) (ses.i.toFun l₂) (s.toFun n₂)) ((Module.neg R) (s.toFun n₂)) := by rw [heq]
        _ = (Module.add R) (ses.i.toFun l₂) ((Module.add R) (s.toFun n₂) ((Module.neg R) (s.toFun n₂))) := Module.add_assoc _ _ _
        _ = ses.i.toFun l₂ := by rw [Module.add_neg, Module.add_zero]
    exact Prod.ext (ses.i_inj l₁ l₂ hi) hn
  · intro m
    let n := ses.p.toFun m
    let diff := (Module.add R) m ((Module.neg R) (s.toFun n))
    have hpdiff : ses.p.toFun diff = (Module.zero R) := by
      change ses.p.toFun ((Module.add R) m ((Module.neg R) (s.toFun n))) = (Module.zero R)
      rw [ses.p.map_add, prop_linearmap_neg, hs, Module.add_neg]
    obtain ⟨l, hl⟩ := (ses.exact diff).mp hpdiff
    refine ⟨(l, n), ?_⟩
    change (Module.add R) (ses.i.toFun l) (s.toFun n) = m
    rw [hl]
    calc (Module.add R) ((Module.add R) m ((Module.neg R) (s.toFun n))) (s.toFun n)
        = (Module.add R) m ((Module.add R) ((Module.neg R) (s.toFun n)) (s.toFun n)) := Module.add_assoc _ _ _
      _ = m := by rw [Module.neg_add, Module.add_zero]
-- @end:v2-c02-s03-thm-splitting-lemma

-- =========================================================================
-- 2.3.2 短完全系列におけるネーター加群の閉性
-- =========================================================================

/-- 加群の昇鎖条件（ネーター加群）。 -/
def IsNoetherianMod (R : Type u) [Ring R] (M : Type v) [Module R M] : Prop :=
  ∀ f : Nat → Submodule R M, (∀ n x, (f n).carrier x → (f (n + 1)).carrier x) →
    ∃ K, ∀ n, K ≤ n → ∀ x, (f n).carrier x → (f K).carrier x

-- @begin:v2-c02-s03-thm-noetherian-ses
theorem thm_noetherian_ses {R : Type u} [Ring R] {L M N : Type v}
    [Module R L] [Module R M] [Module R N] (ses : ShortExact R L M N)
    (hL : IsNoetherianMod R L) (hN : IsNoetherianMod R N) :
    IsNoetherianMod R M := by
  intro f hmono
  let fL : Nat → Submodule R L := fun n => {
    carrier := fun l => (f n).carrier (ses.i.toFun l)
    zero_mem := by rw [prop_linearmap_zero]; exact (f n).zero_mem
    add_mem := fun ha hb => by rw [ses.i.map_add]; exact (f n).add_mem ha hb
    neg_mem := fun ha => by rw [prop_linearmap_neg]; exact (f n).neg_mem ha
    smul_mem := fun r _ ha => by rw [ses.i.map_smul]; exact (f n).smul_mem r ha
  }
  let fN : Nat → Submodule R N := fun n => {
    carrier := fun y => ∃ m, (f n).carrier m ∧ ses.p.toFun m = y
    zero_mem := ⟨(Module.zero R), (f n).zero_mem, prop_linearmap_zero ses.p⟩
    add_mem := by
      rintro _ _ ⟨m₁, h1, rfl⟩ ⟨m₂, h2, rfl⟩
      exact ⟨(Module.add R) m₁ m₂, (f n).add_mem h1 h2, ses.p.map_add m₁ m₂⟩
    neg_mem := by
      rintro _ ⟨m, h1, rfl⟩
      exact ⟨(Module.neg R) m, (f n).neg_mem h1, prop_linearmap_neg ses.p m⟩
    smul_mem := by
      rintro r _ ⟨m, h1, rfl⟩
      exact ⟨Module.smul r m, (f n).smul_mem r h1, ses.p.map_smul r m⟩
  }
  obtain ⟨KL, hKL⟩ := hL fL (fun n l hl => hmono n _ hl)
  obtain ⟨KN, hKN⟩ := hN fN (fun n _ ⟨m, hm, hp⟩ => ⟨m, hmono n m hm, hp⟩)
  let K := max KL KN
  refine ⟨K, fun n hKn m hmn => ?_⟩
  have hp_mem : (fN n).carrier (ses.p.toFun m) := ⟨m, hmn, rfl⟩
  have hKN_le_n : KN ≤ n := Nat.le_trans (Nat.le_max_right KL KN) hKn
  have hKN_le_K : KN ≤ K := Nat.le_max_right KL KN
  have hpK : (fN KN).carrier (ses.p.toFun m) := hKN n hKN_le_n _ hp_mem
  have hmono_le : ∀ a b, a ≤ b → ∀ x, (f a).carrier x → (f b).carrier x := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h => h
    | step _ ih => exact fun x hx => hmono _ x (ih x hx)
  obtain ⟨m₀, hm₀KN, hpm₀⟩ := hpK
  have hm₀K : (f K).carrier m₀ := hmono_le KN K hKN_le_K m₀ hm₀KN
  have hm₀n : (f n).carrier m₀ := hmono_le K n hKn m₀ hm₀K
  have hdiff_p : ses.p.toFun ((Module.add R) m ((Module.neg R) m₀)) = (Module.zero R) := by
    rw [ses.p.map_add, prop_linearmap_neg, hpm₀, Module.add_neg]
  obtain ⟨l, hl⟩ := (ses.exact _).mp hdiff_p
  have hl_n : (fL n).carrier l := by
    change (f n).carrier (ses.i.toFun l)
    rw [hl]
    exact (f n).add_mem hmn ((f n).neg_mem hm₀n)
  have hKL_le_n : KL ≤ n := Nat.le_trans (Nat.le_max_left KL KN) hKn
  have hKL_le_K : KL ≤ K := Nat.le_max_left KL KN
  have hl_KL : (fL KL).carrier l := hKL n hKL_le_n l hl_n
  have hdiff_K : (f K).carrier ((Module.add R) m ((Module.neg R) m₀)) := by
    rw [← hl]
    exact hmono_le KL K hKL_le_K _ hl_KL
  have hsum := (f K).add_mem hdiff_K hm₀K
  have heq : (Module.add R) ((Module.add R) m ((Module.neg R) m₀)) m₀ = m := by
    rw [Module.add_assoc, Module.neg_add, Module.add_zero]
  rwa [heq] at hsum
-- @end:v2-c02-s03-thm-noetherian-ses

end MathTextbook.Vol2.Ch02.ExactNoether
