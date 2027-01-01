module
public import Resonant.SmallBand.Quasi

@[expose] public noncomputable section
namespace Corner.GroundSlice
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}

def Bottom (f : graph S.A) := f ∈ (GroundBand.first S).topologicalClosure

def Rest (w : graph S.A) := ∀ i : ℤ, ⟪vector S.L (0,i),J S.A w⟫_ℂ = 0

lemma Bottom.extend (hf : Bottom f) {P : graph S.A → Prop}
    (hc : IsClosed {u | P u}) (hp : ∀ u ∈ GroundBand.first S, P u) : P f :=
  closure_minimal (show (GroundBand.first S : Set (graph S.A)) ⊆ {u | P u}
    from fun u hu => hp u hu) hc hf

lemma Bottom.upper (hf : Bottom f) (hq : q.1 ≠ 0) : ⟪vector S.L q,J S.A f⟫_ℂ = 0 :=
  hf.extend (P := fun u => ⟪vector S.L q,J S.A u⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun _ hu => no_other hu hq)

lemma bottom_of_orthogonal (ho : ∀ q : Meridian.Index, q.1 ≠ 0 →
    ⟪vector S.L q,J S.A f⟫_ℂ = 0) : Bottom f := by
  let Z := (GroundBand.first S).topologicalClosure
  have hz : Bottom (Z.starProjection f) := Z.starProjection_apply_mem f
  suffices he : f - Z.starProjection f = 0 by rwa [sub_eq_zero.mp he]
  apply mode_total
  intro q
  by_cases hq : q.1 = 0
  · obtain ⟨j,l⟩ := q
    change j = 0 at hq
    subst j
    exact (Submodule.mem_orthogonal _ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := Z) f) _
      ((GroundBand.first S).le_topologicalClosure GroundBand.mem)
  rw [Meridian.diagonal,map_sub,inner_sub_right,ho q hq,hz.upper hq,sub_zero,mul_zero]

lemma Bottom.add (hf : Bottom f) (hg : Bottom g) : Bottom (f+g) :=
  (GroundBand.first S).topologicalClosure.add_mem hf hg

lemma Bottom.sub (hf : Bottom f) (hg : Bottom g) : Bottom (f-g) :=
  (GroundBand.first S).topologicalClosure.sub_mem hf hg

lemma Bottom.scale (hf : Bottom f) (c : ℂ) : Bottom (c • f) :=
  (GroundBand.first S).topologicalClosure.smul_mem _ hf

lemma Rest.gap (hw : Rest w) (H : Ground v S γ) (M : Cylinder) (h : ℝ) :
    γ * Rayleigh.mass w ≤ energy (central S M h) w := by
  apply lower_bound
  rintro ⟨j,k⟩ hj
  by_cases ha : j = 0
  · subst j
    exact hw _
  exact (hj.not_ge ((H.gap _ ha).trans (le_add_of_nonneg_right (sq_nonneg _)))).elim

lemma Rest.split (hw : Rest w) (H : Ground v S γ) (hf : f ∈ GroundBand.first S)
    (M : Cylinder) (h : ℝ) : Split S M h γ f w := by
  refine ⟨hf,?_,hw.gap H M h⟩
  rintro ⟨j,k⟩
  by_cases ha : j = 0
  · subst j
    exact Or.inr (hw _)
  exact Or.inl (no_other hf ha)

end Corner.GroundSlice
