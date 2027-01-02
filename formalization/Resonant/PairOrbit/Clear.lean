module
public import Resonant.PairOrbit.Integral

@[expose] public noncomputable section
namespace Corner.PairOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}
open Orbit ContourJets
open Variation (point angles)
open PairContour (form)
variable {t₀ : Param} {D : Param → Op S}

lemma Clear.near {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → Op S} {c d : X → ℝ} {x : X} (hi : Clear (G x) (c x) (d x))
    (hg : ContDiffAt ℝ ∞ G x) (hc : ContDiffAt ℝ ∞ c x) (hd : ContDiffAt ℝ ∞ d x) :
    ∀ᶠ y in 𝓝 x, Clear (G y) (c y) (d y) := by
  let U := {p : X × ℝ | (form (G p.1) ((c p.1:ℂ) + point (d p.1) p.2)).IsInvertible}
  have hsub : ({x} : Set X) ×ˢ angles ⊆ interior U := by
    rintro ⟨y,θ⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    have hp : ContDiffAt ℝ ∞ (fun p : X × ℝ => point (d p.1) p.2) (x,θ) := by
      unfold point circleMap
      exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (hd.comp _ contDiffAt_fst)).mul
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).mul contDiffAt_const).cexp))
    have hf : ContDiffAt ℝ ∞ (fun p : X × ℝ =>
        form (G p.1) ((c p.1:ℂ) + point (d p.1) p.2)) (x,θ) :=
      (hg.comp _ contDiffAt_fst).sub (PairContour.smulAt
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hc.comp _ contDiffAt_fst)).add hp)
        (Meridian.base S))
    exact mem_interior_iff_mem_nhds.mpr (hf.continuousAt.eventually (hi θ).eventually_nhds)
  obtain ⟨V,W,hv,_,hx,hw,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior hsub
  filter_upwards [hv.eventually_mem (hx rfl)] with y hy θ
  obtain ⟨u,hu,heq⟩ := (periodic_circleMap 0 (d y)).exists_mem_Ico Real.two_pi_pos θ 0
  rw [zero_add] at hu
  rw [point,heq]
  exact (show (y,u) ∈ U from interior_subset (he ⟨hy,hw (Ico_subset_Icc_self hu)⟩))

lemma action_project (hd : Strip.Valid M h)
    (hi : Clear (Strip.operator S M h m) a r) (hj : Clear (rotate S M h m t₀) a r)
    (e : Meridian.H) : action t₀ (ContourJets.project (Strip.operator S M h m) a r e) =
      ContourJets.project (rotate S M h m t₀) a r (action t₀ e) :=
  equivariant (P := (hd.bound S).problem m) (matches_op hd S m t₀) hi hj e

end Corner.PairOrbit
