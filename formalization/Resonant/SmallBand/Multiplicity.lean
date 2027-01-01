module
public import Resonant.SmallBand.Spacing

@[expose] public noncomputable section
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}

open Passage

def Triple (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) : Prop :=
  ∃ (u : Fin 3 → graph S.A) (ev : Fin 3 → ℝ),
    Orthonormal ℂ (fun i => J S.A (u i)) ∧
    ∀ i, |ev i| ≤ h^3 ∧ operator S M h m (u i) = (ev i : ℂ) • dual S (J S.A (u i))

lemma triple (R : Resolution Q) (he : Q.T = operator S M h m)
    (hk : 2 < (R.val ⁻¹' Passage.box h).ncard) :
    Triple S M h m := by
  let T := R.val ⁻¹' Passage.box h
  let := (R.finite (show BddAbove (Passage.box h) from bddAbove_Icc)).fintype
  let F := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := T))).symm
  let d : Fin 3 → ℕ := fun i => F (Fin.castLE hk i)
  have hd : Function.Injective d :=
    Subtype.val_injective.comp (F.injective.comp (Fin.castLE_injective hk))
  refine ⟨R.vec ∘ d,R.val ∘ d,?_,fun i => ⟨box_mem.mp (F (Fin.castLE hk i)).property,?_⟩⟩
  · simp only [Function.comp_apply,R.image]
    exact R.basis.orthonormal.comp d hd
  rw [← he]
  exact R.eig (d i)

lemma locate (H : ShapeSpeed.Control B S (ρ,h) γ C D) (R : Resolution Q)
    (ho : ∀ i, COrdered v (B.Y ρ) h m (i+1) (R.val i)) (i : ℕ) :
    ∃ n τ, ix n τ = i ∧ B.levels ρ h n m τ = R.val i := by
  obtain ⟨n,τ,hn⟩ := Azimuth.occurrence i
  exact ⟨n,τ,by rw [ix,hn,Nat.add_sub_cancel],Azimuth.unique (H.ordered n m τ) (hn.symm ▸ ho i)⟩

lemma unique_label (hc : 0 < h) (hr : 0 < ρ) (hd : ρ⁻¹ ≤ A)
    (he : threshold E A * h^2 < |a|)
    (hk : |(h*ρ*k)^2 - a| ≤ E*h^2)
    (hn : |(h*ρ*n)^2 - a| ≤ E*h^2) : k = n := by
  rcases lt_trichotomy k n with hl|hl|hl
  · exact False.elim (he.not_ge (distinct hl hr hd hc hk hn))
  · exact hl
  exact False.elim (he.not_ge (distinct hl hr hd hc hn hk))

lemma detune (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hc : h^3 ≤ γ/8) (hh : h ≤ 1) (hd : ρ⁻¹ ≤ A)
    (R : Resolution Q) (ho : ∀ i, COrdered v (B.Y ρ) h m (i+1) (R.val i))
    (hk : 2 < (R.val ⁻¹' Passage.box h).ncard) :
    |offset v h m| ≤ threshold (coefficient S γ C + 1) A * h^2 := by
  by_contra! he
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (lt_trans (by decide) hk))
  obtain ⟨n,σ,_,hn⟩ := locate H R ho i
  have h₁ := window H hc hh (show |B.levels ρ h n m σ| ≤ h^3 by rw [hn]; exact box_mem.mp hi)
  apply hk.not_ge
  refine (Set.ncard_le_ncard (t := {ix n false,ix n true}) ?_ ((finite_singleton _).insert _)).trans
    ((Set.ncard_insert_le ..).trans (by simp))
  intro j hj
  obtain ⟨k,τ,hk',hf⟩ := locate H R ho j
  have h₂ := window H hc hh (show |B.levels ρ h k m τ| ≤ h^3 by rw [hf]; exact box_mem.mp hj)
  have hu := unique_label H.valid.hp (show 0 < ρ from H.valid.rho) hd he h₂ h₁
  rw [← hk',hu]
  cases τ <;> simp

theorem alternative (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hc : h^3 ≤ γ/8) (hh : h ≤ 1) (hd : ρ⁻¹ ≤ A) (m : ℕ) :
    (∃ p ≤ 2, CCount v (B.Y ρ) h m (Passage.box h) p) ∨
    (|offset v h m| ≤ threshold (coefficient S γ C + 1) A * h^2 ∧
      Triple S (B.Y ρ) h m) := by
  let U := H.valid.bound S
  let F := U.data H.ground.potential m
  obtain ⟨R⟩ := resolve F.prob
  choose e he hu using F.entry R (Orbit.regular U m)
  have ho := orth_fields R.basis hu
  rcases le_or_gt (R.val ⁻¹' Passage.box h).ncard 2 with ht|ht
  · exact Or.inl ⟨_,ht,F.count R bddAbove_Icc he ho⟩
  exact Or.inr ⟨detune H hc hh hd R (F.ordered R he ho) ht,triple R rfl ht⟩

lemma uniform_inverse (B : Block v P) : ∃ A > 0, ∀ ρ ∈ B.K, ρ⁻¹ ≤ A := by
  obtain ⟨A,hA,hb⟩ := ShapeSpeed.compact_factor B
  refine ⟨A,hA,fun ρ hr => le_trans ?_ (hb ρ hr)⟩
  exact (inv_anti₀ (lt_min zero_lt_one (B.smooth (B.inside hr)).1) (min_le_right 1 ρ))

end Corner.SmallBand
